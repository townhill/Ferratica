package polynomial

// ResidueReduceHypertangent applies residue reduction in hypertangent towers.
//
// For simple reduced h in k(t), the residue criterion and Rothstein-Trager
// reduction are valid for general monomial extensions (Bronstein §5.6), so we
// use the same mathematically exact routine as other monomial types.
func ResidueReduceHypertangent(num, den *PolyOverField, D *DiffOperator, fieldVar string) ([]LogPart, bool, error) {
	_ = fieldVar // kept for API compatibility with hypertangent call sites
	return ResidueReduce(num, den, D)
}
