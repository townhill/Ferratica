package polynomial

import "sort"

// sortedDerivationVars returns derivation variables in deterministic lexicographic order.
func sortedDerivationVars(D *DiffOperator) []string {
	if D == nil || D.VarDeriv == nil {
		return nil
	}
	vars := make([]string, 0, len(D.VarDeriv))
	for v := range D.VarDeriv {
		vars = append(vars, v)
	}
	sort.Strings(vars)
	return vars
}
