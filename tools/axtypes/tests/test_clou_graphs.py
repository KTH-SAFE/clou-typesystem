"""Integration tests: run the containment checker over REAL Clou witness graphs
exported by the ported (LLVM-18) Clou, and confirm it reproduces Clou's own
transmitter detection.

Each `cloupy_graph_<n0>_<n1>_..._<tx>.json` is a leakage witness Clou's SMT
engine found; the file name encodes the leak chain's node refs, the last being
the transmitter.  The containment checker must (a) report the graph as NOT
contained and (b) flag the transmitter's address observation as <L,H>.
"""
import glob
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from loader import load_clou_graph
from typecheck import check_containment

DATA = os.path.join(os.path.dirname(__file__), "data")


def transmitter_ref(path: str) -> int:
    nums = re.findall(r"\d+", os.path.basename(path))
    return int(nums[-1])   # last ref in cloupy_graph_..._<tx>.json is the transmitter


class TestClouWitnessGraphs(unittest.TestCase):
    def _graphs(self):
        return sorted(glob.glob(os.path.join(DATA, "cloupy_graph_*.json")))

    def test_data_present(self):
        self.assertTrue(self._graphs(), "no exported witness graphs in tests/data")

    def test_every_witness_flagged_as_leak(self):
        for path in self._graphs():
            g = load_clou_graph(path)
            ok, viol = check_containment(g)
            self.assertFalse(ok, f"{os.path.basename(path)} is a leak witness but "
                                 f"containment held")
            self.assertTrue(viol)

    def test_transmitter_is_flagged(self):
        for path in self._graphs():
            g = load_clou_graph(path)
            _ok, viol = check_containment(g)
            flagged_addr = {v.eid for v in viol if v.obs_name == "AddrObs"}
            tx = transmitter_ref(path)
            self.assertIn(tx, flagged_addr,
                          f"{os.path.basename(path)}: transmitter {tx} not flagged "
                          f"(flagged AddrObs = {sorted(flagged_addr)})")

    def test_flagged_are_transient_array_reads_or_writes(self):
        # Every flagged AddrObs must be a memory event whose address genuinely
        # depends on a seeded (transient, addr-indexed) event -- i.e. not a
        # spurious flag on a fixed-address access.
        for path in self._graphs():
            g = load_clou_graph(path)
            _ok, viol = check_containment(g)
            for v in viol:
                if v.obs_name == "AddrObs":
                    self.assertTrue(g.events[v.eid].is_memory())
                    self.assertTrue(g.addr_sources(v.eid),
                                    f"{v.eid} flagged but has no addr predecessors")

    def test_no_secret_seed_means_contained(self):
        # Sanity: with the secret policy disabled (no <L,H> seeds), the same
        # graphs are trivially contained -- confirms leaks come only from the
        # confidentiality seeds, exactly as the paper intends.
        for path in self._graphs():
            g = load_clou_graph(path, secret_seed=False)
            ok, viol = check_containment(g)
            self.assertTrue(ok, f"{os.path.basename(path)} flagged without any "
                                f"secret seed: {viol}")


if __name__ == "__main__":
    unittest.main()
