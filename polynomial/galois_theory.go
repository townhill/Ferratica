package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

type galoisClassification struct {
	Group       string
	Order       string
	Solvable    bool
	Unsupported bool
	Reason      string
	Details     []string
}

// GaloisGroupString returns a conservative exact Galois-group classification
// for low-degree polynomials over Q. Unsupported cases are reported explicitly
// instead of guessed.
func GaloisGroupString(polyExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	poly, err := parseStandalonePoly(polyExpr, variable)
	if err != nil {
		return "", err
	}
	cls, err := classifyGaloisGroupQ(poly)
	if err != nil {
		return "", err
	}
	return formatGaloisClassification(cls), nil
}

// SolvableByRadicalsString reports whether the supported Galois classifier
// certifies solvability by radicals.
func SolvableByRadicalsString(polyExpr, variable string) (string, error) {
	variable = normalizeStandaloneVariable(variable, "x")
	poly, err := parseStandalonePoly(polyExpr, variable)
	if err != nil {
		return "", err
	}
	cls, err := classifyGaloisGroupQ(poly)
	if err != nil {
		return "", err
	}
	if cls.Unsupported {
		return "unsupported (" + cls.Reason + ")", nil
	}
	if cls.Solvable {
		return "true (group " + cls.Group + " is solvable)", nil
	}
	return "false (group " + cls.Group + " is not solvable)", nil
}

// PolynomialAutomorphismGroupString summarizes the splitting-field automorphism
// group when the low-degree Galois classifier can certify it.
func PolynomialAutomorphismGroupString(polyExpr, variable string) (string, error) {
	group, err := GaloisGroupString(polyExpr, variable)
	if err != nil {
		return "", err
	}
	return "Aut_Q(splitting field) = " + group, nil
}

func classifyGaloisGroupQ(poly *PolyOverField) (*galoisClassification, error) {
	poly = normalizePolyOverFieldInput(poly)
	if poly == nil || poly.IsZero() {
		return nil, fmt.Errorf("galois_group requires a nonzero polynomial")
	}
	deg := poly.Degree()
	if deg <= 0 {
		return &galoisClassification{Group: "trivial", Order: "1", Solvable: true, Details: []string{"constant polynomial"}}, nil
	}
	if deg > 4 {
		return &galoisClassification{Unsupported: true, Reason: fmt.Sprintf("degree %d exceeds the implemented low-degree Q-polynomial classifier", deg)}, nil
	}
	disc, err := discriminantRatQ(poly)
	if err != nil {
		return nil, err
	}
	if disc.Sign() == 0 {
		return &galoisClassification{Unsupported: true, Reason: "polynomial is not separable over Q (discriminant is zero)"}, nil
	}
	discSquare := isRatSquare(disc)
	factors, err := FactorUnivariateQ(poly)
	if err != nil {
		return nil, err
	}
	nonconstant := nonconstantFactors(factors)
	degrees := factorDegreeList(nonconstant)

	switch deg {
	case 1:
		return &galoisClassification{Group: "trivial", Order: "1", Solvable: true, Details: []string{"linear polynomial"}}, nil
	case 2:
		return classifyQuadraticGalois(nonconstant, disc, discSquare), nil
	case 3:
		return classifyCubicGalois(nonconstant, disc, discSquare), nil
	case 4:
		return classifyQuarticGalois(poly, nonconstant, degrees, disc, discSquare)
	default:
		return &galoisClassification{Unsupported: true, Reason: "unsupported degree"}, nil
	}
}

func classifyQuadraticGalois(nonconstant []*PolyOverField, disc *big.Rat, discSquare bool) *galoisClassification {
	if len(nonconstant) >= 2 {
		return &galoisClassification{Group: "trivial", Order: "1", Solvable: true, Details: []string{"quadratic splits over Q"}}
	}
	if discSquare {
		return &galoisClassification{Group: "trivial", Order: "1", Solvable: true, Details: []string{"square discriminant"}}
	}
	return &galoisClassification{Group: "C2", Order: "2", Solvable: true, Details: []string{"irreducible quadratic", "discriminant=" + disc.RatString() + " is not a square"}}
}

func classifyCubicGalois(nonconstant []*PolyOverField, disc *big.Rat, discSquare bool) *galoisClassification {
	degrees := factorDegreeList(nonconstant)
	if len(nonconstant) >= 3 {
		return &galoisClassification{Group: "trivial", Order: "1", Solvable: true, Details: []string{"cubic splits over Q"}}
	}
	if sameIntSlice(degrees, []int{1, 2}) {
		return &galoisClassification{Group: "C2", Order: "2", Solvable: true, Details: []string{"linear factor plus irreducible quadratic"}}
	}
	if len(nonconstant) == 1 && nonconstant[0].Degree() == 3 {
		if discSquare {
			return &galoisClassification{Group: "A3", Order: "3", Solvable: true, Details: []string{"irreducible cubic", "discriminant=" + disc.RatString() + " is a square"}}
		}
		return &galoisClassification{Group: "S3", Order: "6", Solvable: true, Details: []string{"irreducible cubic", "discriminant=" + disc.RatString() + " is not a square"}}
	}
	return &galoisClassification{Unsupported: true, Reason: "unsupported cubic factorization pattern"}
}

func classifyQuarticGalois(poly *PolyOverField, nonconstant []*PolyOverField, degrees []int, disc *big.Rat, discSquare bool) (*galoisClassification, error) {
	switch {
	case sameIntSlice(degrees, []int{1, 1, 1, 1}):
		return &galoisClassification{Group: "trivial", Order: "1", Solvable: true, Details: []string{"quartic splits over Q"}}, nil
	case sameIntSlice(degrees, []int{1, 1, 2}):
		return &galoisClassification{Group: "C2", Order: "2", Solvable: true, Details: []string{"two rational roots plus irreducible quadratic"}}, nil
	case sameIntSlice(degrees, []int{1, 3}):
		cubicDisc, err := discriminantRatQ(nonconstant[1])
		if err != nil {
			return nil, err
		}
		return classifyCubicGalois([]*PolyOverField{nonconstant[1]}, cubicDisc, isRatSquare(cubicDisc)), nil
	case sameIntSlice(degrees, []int{2, 2}):
		return classifyTwoQuadraticQuartic(nonconstant)
	case sameIntSlice(degrees, []int{4}):
		return classifyIrreducibleQuarticGalois(poly, disc, discSquare)
	default:
		return &galoisClassification{Unsupported: true, Reason: "unsupported quartic factorization pattern"}, nil
	}
}

func classifyTwoQuadraticQuartic(factors []*PolyOverField) (*galoisClassification, error) {
	if len(factors) != 2 {
		return &galoisClassification{Unsupported: true, Reason: "invalid quadratic-quadratic factorization"}, nil
	}
	d1, err := discriminantRatQ(factors[0])
	if err != nil {
		return nil, err
	}
	d2, err := discriminantRatQ(factors[1])
	if err != nil {
		return nil, err
	}
	if isRatSquare(new(big.Rat).Quo(d1, d2)) {
		return &galoisClassification{Group: "C2", Order: "2", Solvable: true, Details: []string{"two quadratic factors with the same discriminant square class"}}, nil
	}
	return &galoisClassification{Group: "V4", Order: "4", Solvable: true, Details: []string{"two quadratic factors with independent discriminant square classes"}}, nil
}

func classifyIrreducibleQuarticGalois(poly *PolyOverField, disc *big.Rat, discSquare bool) (*galoisClassification, error) {
	resolvent, err := quarticResolventCubic(poly)
	if err != nil {
		return nil, err
	}
	resDegrees, err := cubicResolventDegreePatternQ(resolvent)
	if err != nil {
		return nil, err
	}
	resDetail := "resolvent_degrees=" + formatIntSlice(resDegrees)
	switch {
	case sameIntSlice(resDegrees, []int{3}):
		if discSquare {
			return &galoisClassification{Group: "A4", Order: "12", Solvable: true, Details: []string{"irreducible quartic", "irreducible cubic resolvent", "square discriminant", resDetail}}, nil
		}
		return &galoisClassification{Group: "S4", Order: "24", Solvable: false, Details: []string{"irreducible quartic", "irreducible cubic resolvent", "nonsquare discriminant", resDetail}}, nil
	case discSquare:
		return &galoisClassification{Group: "V4", Order: "4", Solvable: true, Details: []string{"irreducible quartic", "reducible cubic resolvent", "square discriminant", resDetail}}, nil
	default:
		return &galoisClassification{Unsupported: true, Reason: "irreducible quartic has reducible resolvent and nonsquare discriminant; distinguishing C4 from D4 needs an additional classifier", Details: []string{resDetail}}, nil
	}
}

func cubicResolventDegreePatternQ(resolvent *PolyOverField) ([]int, error) {
	resolvent = normalizePolyOverFieldInput(resolvent)
	if resolvent == nil || resolvent.Degree() != 3 {
		return nil, fmt.Errorf("quartic resolvent must be cubic")
	}
	if split, ok := splitByRationalRoot(resolvent); ok && len(split) == 2 {
		degrees := []int{1}
		quadratic := normalizePolyOverFieldInput(split[1])
		if quadratic != nil && quadratic.Degree() == 2 {
			qFactors, err := FactorUnivariateQ(quadratic)
			if err != nil {
				return nil, err
			}
			degrees = append(degrees, factorDegreeList(nonconstantFactors(qFactors))...)
			sort.Ints(degrees)
			return degrees, nil
		}
		if quadratic != nil && quadratic.Degree() > 0 {
			degrees = append(degrees, quadratic.Degree())
			sort.Ints(degrees)
			return degrees, nil
		}
	}
	resFactors, err := FactorUnivariateQ(resolvent)
	if err != nil {
		return nil, err
	}
	return factorDegreeList(nonconstantFactors(resFactors)), nil
}

func quarticResolventCubic(poly *PolyOverField) (*PolyOverField, error) {
	coeffs := make([]*big.Rat, 5)
	for i := 0; i <= 4; i++ {
		c, err := polyCoeffRatQ(poly, i)
		if err != nil {
			return nil, err
		}
		coeffs[i] = c
	}
	lc := coeffs[4]
	if lc.Sign() == 0 {
		return nil, fmt.Errorf("quartic leading coefficient is zero")
	}
	a := new(big.Rat).Quo(coeffs[3], lc)
	b := new(big.Rat).Quo(coeffs[2], lc)
	c := new(big.Rat).Quo(coeffs[1], lc)
	d := new(big.Rat).Quo(coeffs[0], lc)

	y := poly.Var
	if y == "" {
		y = "x"
	}
	r := NewPolyOverFieldMonomial(y, rationalOne, 3)
	r = r.Add(NewPolyOverFieldMonomial(y, NewRationalConst(new(big.Rat).Neg(b)), 2))
	acMinus4d := new(big.Rat).Sub(new(big.Rat).Mul(a, c), new(big.Rat).Mul(big.NewRat(4, 1), d))
	r = r.Add(NewPolyOverFieldMonomial(y, NewRationalConst(acMinus4d), 1))
	fourBD := new(big.Rat).Mul(big.NewRat(4, 1), new(big.Rat).Mul(b, d))
	a2d := new(big.Rat).Mul(new(big.Rat).Mul(a, a), d)
	c2 := new(big.Rat).Mul(c, c)
	constant := new(big.Rat).Sub(new(big.Rat).Sub(fourBD, a2d), c2)
	return r.Add(NewPolyOverFieldConst(NewRationalConst(constant))), nil
}

func discriminantRatQ(poly *PolyOverField) (*big.Rat, error) {
	disc, err := Discriminant(poly)
	if err != nil {
		return nil, err
	}
	r, ok := rationalFuncAsRat(disc)
	if !ok {
		return nil, fmt.Errorf("galois_group currently requires a rational discriminant")
	}
	return r, nil
}

func polyCoeffRatQ(poly *PolyOverField, exp int) (*big.Rat, error) {
	rf := coeffAtPolyOverField(poly, exp)
	r, ok := rationalFuncAsRat(rf)
	if !ok {
		return nil, fmt.Errorf("galois_group currently requires rational coefficients")
	}
	return r, nil
}

func nonconstantFactors(factors []*PolyOverField) []*PolyOverField {
	out := make([]*PolyOverField, 0, len(factors))
	for _, f := range factors {
		f = normalizePolyOverFieldInput(f)
		if f != nil && f.Degree() > 0 {
			out = append(out, f)
		}
	}
	sort.Slice(out, func(i, j int) bool {
		return out[i].Degree() < out[j].Degree()
	})
	return out
}

func factorDegreeList(factors []*PolyOverField) []int {
	degrees := make([]int, 0, len(factors))
	for _, f := range factors {
		if f != nil && f.Degree() > 0 {
			degrees = append(degrees, f.Degree())
		}
	}
	sort.Ints(degrees)
	return degrees
}

func sameIntSlice(got, want []int) bool {
	if len(got) != len(want) {
		return false
	}
	for i := range got {
		if got[i] != want[i] {
			return false
		}
	}
	return true
}

func formatIntSlice(values []int) string {
	parts := make([]string, len(values))
	for i, v := range values {
		parts[i] = fmt.Sprintf("%d", v)
	}
	return "[" + strings.Join(parts, ",") + "]"
}

func isRatSquare(r *big.Rat) bool {
	if r == nil || r.Sign() < 0 {
		return false
	}
	num := new(big.Int).Abs(r.Num())
	den := new(big.Int).Set(r.Denom())
	return isBigIntSquare(num) && isBigIntSquare(den)
}

func isBigIntSquare(n *big.Int) bool {
	if n == nil || n.Sign() < 0 {
		return false
	}
	root := new(big.Int).Sqrt(n)
	return new(big.Int).Mul(root, root).Cmp(n) == 0
}

func formatGaloisClassification(cls *galoisClassification) string {
	if cls == nil {
		return "unsupported (no classification)"
	}
	if cls.Unsupported {
		out := "unsupported (" + cls.Reason + ")"
		if len(cls.Details) > 0 {
			out += "; " + strings.Join(cls.Details, "; ")
		}
		return out
	}
	parts := []string{"group=" + cls.Group, "order=" + cls.Order}
	if cls.Solvable {
		parts = append(parts, "solvable_by_radicals=true")
	} else {
		parts = append(parts, "solvable_by_radicals=false")
	}
	parts = append(parts, cls.Details...)
	return strings.Join(parts, "; ")
}
