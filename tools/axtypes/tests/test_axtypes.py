"""Extensive tests for the value-sensitive type system (Phase 0).

Run:  python3 -m unittest discover -s tools/axtypes/tests -v
(with tools/axtypes on PYTHONPATH; the run script sets that up).
"""
import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

from lattice import Ty, L, H, PUBLIC, LEAK, SECRET, join_all, lvl_leq
from graph import Graph, READ, WRITE, BRANCH
from typecheck import (event_typing, Typing, check_containment,
                    cache_observer_obsset, no_refine)
import cases


class TestLattice(unittest.TestCase):
    def test_elements(self):
        self.assertEqual((PUBLIC.a, PUBLIC.t), (L, L))
        self.assertEqual((LEAK.a, LEAK.t), (L, H))
        self.assertEqual((SECRET.a, SECRET.t), (H, H))

    def test_join(self):
        self.assertEqual(PUBLIC.join(LEAK), LEAK)
        self.assertEqual(PUBLIC.join(SECRET), SECRET)
        self.assertEqual(LEAK.join(SECRET), SECRET)
        self.assertEqual(LEAK.join(PUBLIC), LEAK)

    def test_stability(self):
        self.assertTrue(PUBLIC.stable())
        self.assertTrue(SECRET.stable())
        self.assertFalse(LEAK.stable())
        self.assertTrue(LEAK.is_unstable_leak())
        self.assertFalse(SECRET.is_unstable_leak())

    def test_invariant_enforced(self):
        # <H,L> violates lA <= lT and must be rejected.
        with self.assertRaises(ValueError):
            Ty(H, L)

    def test_empty_join(self):
        self.assertEqual(join_all([]), PUBLIC)


class TestEventRules(unittest.TestCase):
    """Each event-typing rule in isolation (Fig. 2)."""

    def test_base(self):
        g = Graph()
        g.add_event(0, READ, base=SECRET)
        g.add_event(1, READ, base=PUBLIC)
        g.add_event(2, READ, base=LEAK)
        gamma = event_typing(g)
        self.assertEqual(gamma[0], SECRET)
        self.assertEqual(gamma[1], PUBLIC)
        self.assertEqual(gamma[2], LEAK)

    def test_rf_propagates_both_components(self):
        # rf carries a secret in BOTH architectural and target views.
        g = Graph()
        g.add_event(0, WRITE, base=SECRET)
        g.add_event(1, READ)
        g.add("rf", 0, 1)
        gamma = event_typing(g)
        self.assertEqual(gamma[1], SECRET)  # <H,H>, not <L,H>

    def test_data_propagates_both_components(self):
        g = Graph()
        g.add_event(0, READ, base=SECRET)
        g.add_event(1, WRITE)
        g.add("data", 0, 1)
        gamma = event_typing(g)
        self.assertEqual(gamma[1], SECRET)

    def test_trfx_raises_only_target(self):
        # T-RFX is the sole rule that can make lA != lT.
        g = Graph()
        g.add_event(0, WRITE, base=SECRET)
        g.add_event(1, READ)                 # transient read, no rf
        g.add("rfx", 0, 1)
        gamma = event_typing(g)
        self.assertEqual(gamma[1], LEAK)     # <L,H>

    def test_rfx_does_not_touch_architectural(self):
        g = Graph()
        g.add_event(0, WRITE, base=SECRET)
        g.add_event(1, READ)
        g.add("rfx", 0, 1)
        gamma = event_typing(g)
        self.assertEqual(gamma[1].a, L)      # architectural stays public
        self.assertEqual(gamma[1].t, H)

    def test_transitive_propagation(self):
        # secret -> data -> data chain
        g = Graph()
        g.add_event(0, READ, base=SECRET)
        g.add_event(1, WRITE)
        g.add_event(2, READ)
        g.add("data", 0, 1)
        g.add("rf", 1, 2)
        gamma = event_typing(g)
        self.assertEqual(gamma[2], SECRET)

    def test_pair_invariant_preserved(self):
        # Lemma 1: pi_A(Gamma*(e)) <= pi_T(Gamma*(e)) for all events, all cases.
        for builder in (cases.spectre_v1, cases.spectre_v4, cases.spectre_rsb):
            g, _ = builder()
            gamma = event_typing(g)
            for eid, ty in gamma.items():
                self.assertTrue(lvl_leq(ty.a, ty.t),
                                f"{builder.__name__} event {eid}: {ty} violates lA<=lT")


class TestObservationRules(unittest.TestCase):
    def test_d_addr_joins_addr_predecessors_and_base(self):
        g = Graph()
        g.add_event(0, READ, base=LEAK)      # secret-on-target index
        g.add_event(1, READ, base_addr=PUBLIC)
        g.add("addr", 0, 1)
        ty = Typing(g)
        self.assertEqual(ty.AddrTy(1), LEAK)   # address inherits <L,H>
        self.assertEqual(ty.ValObs(1), PUBLIC)  # value stays public

    def test_d_addr_base_seed(self):
        g = Graph()
        g.add_event(0, READ, base_addr=SECRET)  # secret base pointer
        ty = Typing(g)
        self.assertEqual(ty.AddrTy(0), SECRET)

    def test_d_pred_and_d_ctrl_chain(self):
        g = Graph()
        g.add_event(0, READ, base=SECRET)
        g.add_event(1, BRANCH)
        g.add_event(2, READ)
        g.add("data", 0, 1)   # predicate depends on secret
        g.add("ctrl", 1, 2)   # event 2 guarded by branch 1
        ty = Typing(g)
        self.assertEqual(ty.PredTy(1), SECRET)
        self.assertEqual(ty.CtrlTy(2), SECRET)

    def test_multi_source_addr_join(self):
        g = Graph()
        g.add_event(0, READ, base=PUBLIC)
        g.add_event(1, READ, base=LEAK)
        g.add_event(2, READ)
        g.add("addr", 0, 2)
        g.add("addr", 1, 2)
        ty = Typing(g)
        self.assertEqual(ty.AddrTy(2), LEAK)  # join over both predecessors


class TestCaseStudies(unittest.TestCase):
    """Exact reproduction of the paper's Figures 4-5."""

    def _check_gamma(self, g, expected):
        gamma = event_typing(g)
        for eid, ty in expected["gamma"].items():
            self.assertEqual(gamma[eid], ty,
                             f"event {eid} ({g.events[eid].name}): got {gamma[eid]}, want {ty}")

    def test_spectre_v1(self):
        g, exp = cases.spectre_v1()
        self._check_gamma(g, exp)
        ty = Typing(g)
        self.assertEqual(ty.AddrTy(16), exp["AddrTy_6S"])   # <L,H> leak
        self.assertEqual(ty.AddrTy(15), exp["AddrTy_5S"])   # <L,L> stable
        self.assertEqual(ty.PredTy(3), exp["PredTy_b"])
        ok, viol = check_containment(g)
        self.assertFalse(ok)
        leaks = {(v.obs_name, v.eid) for v in viol}
        self.assertEqual(leaks, exp["leaks"])

    def test_spectre_v1_slh_refinement(self):
        g, refine, exp = cases.spectre_v1_slh()
        ty = Typing(g, refine)
        self.assertEqual(ty.AddrTy(16), exp["AddrTy_6S"])   # refined to <L,L>
        ok, viol = check_containment(g, refine)
        self.assertTrue(ok, f"SLH should restore containment, got {viol}")

    def test_spectre_v4(self):
        g, exp = cases.spectre_v4()
        self._check_gamma(g, exp)
        ty = Typing(g)
        self.assertEqual(ty.AddrTy(3), exp["AddrTy_t"])
        ok, viol = check_containment(g)
        self.assertFalse(ok)
        self.assertEqual({(v.obs_name, v.eid) for v in viol}, exp["leaks"])

    def test_spectre_rsb(self):
        g, exp = cases.spectre_rsb()
        self._check_gamma(g, exp)
        ty = Typing(g)
        self.assertEqual(ty.AddrTy(5), exp["AddrTy_g2"])
        self.assertEqual(ty.PredTy(3), exp["PredTy_bret"])
        ok, viol = check_containment(g)
        self.assertFalse(ok)
        self.assertEqual({(v.obs_name, v.eid) for v in viol}, exp["leaks"])


class TestContainmentProperties(unittest.TestCase):
    def test_public_program_is_contained(self):
        # No secret anywhere => everything stable => containment holds.
        g = Graph()
        g.add_event(0, READ)
        g.add_event(1, READ)
        g.add("addr", 0, 1)
        g.add("rf", 0, 1)
        ok, viol = check_containment(g)
        self.assertTrue(ok)
        self.assertEqual(viol, [])

    def test_secret_stable_is_contained(self):
        # <H,H> everywhere is stable (secret in both views) -> not a leak.
        g = Graph()
        g.add_event(0, READ, base=SECRET)
        g.add_event(1, READ, base_addr=SECRET)
        g.add("addr", 0, 1)
        ok, viol = check_containment(g)
        self.assertTrue(ok, f"stable <H,H> must not be flagged: {viol}")

    def test_refinement_monotone_lowers(self):
        # Refinement can only lower; adding SLH fact must not create new leaks.
        g, exp = cases.spectre_v1()
        ok0, v0 = check_containment(g)

        def refine(obs, eid, tau):
            if obs == "AddrObs" and eid == 16:
                return Ty(tau.a, tau.a)
            return tau
        ok1, v1 = check_containment(g, refine)
        self.assertFalse(ok0)
        self.assertTrue(ok1)
        self.assertTrue(len(v1) <= len(v0))


if __name__ == "__main__":
    unittest.main()
