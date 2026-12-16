package polynomial

import "fmt"

// PAdicInverseModXk computes f^{-1} modulo x^k using p-adic Newton iteration
// (MCA Algorithm 9.10), when f(0) is a unit.
func PAdicInverseModXk(f *PolyOverField, k int, varName string) (*PolyOverField, error) {
	if f == nil {
		return nil, fmt.Errorf("p-adic inverse: f must not be nil")
	}
	if k <= 0 {
		return nil, fmt.Errorf("p-adic inverse: k must be positive")
	}
	if varName == "" {
		if f.Var != "" {
			varName = f.Var
		} else {
			varName = "x"
		}
	}
	inv, ok, err := invertSeriesPolyOverField(f, k, varName)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, fmt.Errorf("p-adic inverse: polynomial is not invertible modulo x^%d", k)
	}
	return inv, nil
}

// PAdicRootModXk computes an r-th root h modulo x^k with h(0)=1 and
// h^r ≡ f (mod x^k), using p-adic Newton iteration (MCA Algorithm 9.22).
func PAdicRootModXk(f *PolyOverField, r, k int, varName string) (*PolyOverField, error) {
	if f == nil {
		return nil, fmt.Errorf("p-adic root: f must not be nil")
	}
	if r <= 1 {
		return nil, fmt.Errorf("p-adic root: r must be > 1")
	}
	if k <= 0 {
		return nil, fmt.Errorf("p-adic root: k must be positive")
	}
	if varName == "" {
		if f.Var != "" {
			varName = f.Var
		} else {
			varName = "x"
		}
	}
	root, ok, err := functionalSeriesRootPolyOverField(f, r, k, varName)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, fmt.Errorf("p-adic root: no %d-th root with constant term 1 modulo x^%d", r, k)
	}
	return root, nil
}

// PAdicInverseModXkModP computes f^{-1} modulo x^k over F_p.
func PAdicInverseModXkModP(f *PolyModP, k int) (*PolyModP, error) {
	if f == nil {
		return nil, fmt.Errorf("p-adic inverse mod p: f must not be nil")
	}
	if k <= 0 {
		return nil, fmt.Errorf("p-adic inverse mod p: k must be positive")
	}
	inv, ok := polyModPSeriesInverse(f, k)
	if !ok {
		return nil, fmt.Errorf("p-adic inverse mod p: polynomial is not invertible modulo x^%d", k)
	}
	return inv, nil
}

// PAdicRootModXkModP computes an r-th root h modulo x^k over F_p with h(0)=1.
func PAdicRootModXkModP(f *PolyModP, r, k int) (*PolyModP, error) {
	if f == nil {
		return nil, fmt.Errorf("p-adic root mod p: f must not be nil")
	}
	if r <= 1 {
		return nil, fmt.Errorf("p-adic root mod p: r must be > 1")
	}
	if k <= 0 {
		return nil, fmt.Errorf("p-adic root mod p: k must be positive")
	}
	root, ok, err := functionalSeriesRootModP(f, r, k)
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, fmt.Errorf("p-adic root mod p: no %d-th root with constant term 1 modulo x^%d", r, k)
	}
	return root, nil
}
