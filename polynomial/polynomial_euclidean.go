package polynomial

import "fmt"

// PolyDivStringResult is the standalone textual quotient/remainder record.
type PolyDivStringResult struct {
	Quotient  string
	Remainder string
}

// PolyDivString computes exact univariate polynomial division.
func PolyDivString(fExpr, gExpr, variable string) (*PolyDivStringResult, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	f, err := parseStandalonePoly(fExpr, variable)
	if err != nil {
		return nil, err
	}
	g, err := parseStandalonePoly(gExpr, variable)
	if err != nil {
		return nil, err
	}
	q, r, err := PolyDivide(f, g)
	if err != nil {
		return nil, err
	}
	return &PolyDivStringResult{
		Quotient:  q.String(),
		Remainder: r.String(),
	}, nil
}

// PolyGCDString is a user-facing alias for GCDString.
func PolyGCDString(fExpr, gExpr, variable string) (string, error) {
	return GCDString(fExpr, gExpr, variable)
}

// PolyXGCDString is a user-facing alias for XGCDString.
func PolyXGCDString(fExpr, gExpr, variable string) (*XGCDStringResult, error) {
	return XGCDString(fExpr, gExpr, variable)
}

// PolyCoprimeString reports whether two univariate polynomials are coprime.
func PolyCoprimeString(fExpr, gExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	f, err := parseStandalonePoly(fExpr, variable)
	if err != nil {
		return "", err
	}
	g, err := parseStandalonePoly(gExpr, variable)
	if err != nil {
		return "", err
	}
	d, err := PolyGCD(f, g)
	if err != nil {
		return "", err
	}
	if d.Degree() == 0 {
		return "true (gcd = 1)", nil
	}
	return fmt.Sprintf("false (gcd = %s)", d.String()), nil
}
