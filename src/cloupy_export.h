#pragma once

#include "aeg/aeg.h"
#include "util/z3.h"
#include <string>
#include <vector>

namespace cloupy {

/**
 * Export an AEG execution to ClouPy JSON format (cloupy-graph-v1).
 * 
 * @param aeg The analyzed execution graph
 * @param eval Z3 model evaluation for this execution
 * @param output_path Path to write JSON file
 * @param exec_window Set of nodes in this execution (empty = all nodes)
 */
void export_graph_to_json(
    const aeg::AEG& aeg,
    const z3::eval& eval,
    const std::string& output_path,
    const NodeRefSet& exec_window = NodeRefSet()
);

/**
 * Export multiple executions (useful when multiple leakages are found).
 */
void export_all_executions(
    const aeg::AEG& aeg,
    const std::vector<std::pair<z3::eval, NodeRefSet>>& executions,
    const std::string& base_output_dir
);

} // namespace cloupy
