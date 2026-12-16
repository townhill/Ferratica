package cmd

func init() {
	entries := []replCommandHelpEntry{
		{Name: "hamming_weight", Usage: "hamming_weight(vector[, p])", Description: "Hamming weight over integers or GF(p)", Example: "hamming_weight([1,0,2,0], 3)", Topic: "coding"},
		{Name: "hamming_distance", Usage: "hamming_distance(left, right[, p])", Description: "Hamming distance between equal-length words", Example: "hamming_distance([1,0,1], [0,0,1], 2)", Topic: "coding"},
		{Name: "linear_code_encode", Usage: "linear_code_encode(generator, message, p)", Description: "Encode a message row vector with a generator matrix over GF(p)", Example: "linear_code_encode([[1,0,1],[0,1,1]], [1,1], 2)", Topic: "coding"},
		{Name: "linear_code_data", Usage: "linear_code_data(generator, p[, max_codewords])", Description: "Linear-code rank, parity-check matrix, and bounded exact minimum-distance data over GF(p)", Example: "linear_code_data([[1,0,1],[0,1,1]], 2)", Topic: "coding"},
		{Name: "syndrome", Usage: "syndrome(H, received, p)", Description: "Compute H*r^T over GF(p)", Example: "syndrome([[1,0,1],[0,1,1]], [1,0,0], 2)", Topic: "coding"},
		{Name: "syndrome_decode", Usage: "syndrome_decode(H, received, p[, max_weight])", Description: "Bounded minimum-weight syndrome decoding over GF(p)", Example: "syndrome_decode([[0,0,0,1,1,1,1],[0,1,1,0,0,1,1],[1,0,1,0,1,0,1]], [1,0,0,0,0,0,0], 2, 1)", Topic: "coding"},
		{Name: "hamming_code_data", Usage: "hamming_code_data(r[, p])", Description: "Construct q-ary Hamming-code parity-check data over prime GF(p)", Example: "hamming_code_data(3, 2)", Topic: "coding"},
		{Name: "reed_solomon_data", Usage: "reed_solomon_data(n, k, p[, evaluation_points])", Description: "Prime-field Reed-Solomon evaluation-code generator and MDS parameters", Example: "reed_solomon_data(5, 3, 7)", Topic: "coding"},
		{Name: "bch_code_data", Usage: "bch_code_data(n, delta, q)", Description: "BCH designed-distance summary with explicit generator-polynomial construction status", Example: "bch_code_data(7, 3, 2)", Topic: "coding"},
	}
	for _, entry := range entries {
		replCommandHelpRegistry[entry.Name] = entry
		replStandaloneCommands[entry.Name] = true
		replCommandTopics[entry.Name] = entry.Topic
	}
}
