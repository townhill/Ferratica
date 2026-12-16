package polynomial

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

// AlgebraicSeriesDataString reports the differential-field and singularity
// data attached to an algebraic power series m(x,y)=0.
func AlgebraicSeriesDataString(polyRaw, xRaw, yRaw string) (string, error) {
	xVar := normalizeStandaloneVariable(xRaw, "x")
	yVar := normalizeStandaloneVariable(yRaw, "y")
	m, mMV, err := parseAlgebraicSeriesPolynomial(polyRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	dy, err := m.Differentiate()
	if err != nil {
		return "", fmt.Errorf("algebraic_series_data: failed y-derivative: %w", err)
	}
	branch := "0"
	if !dy.IsZero() {
		if res, err := Resultant(m, dy); err == nil && res != nil {
			branch = res.String()
		} else {
			return "", fmt.Errorf("algebraic_series_data: branch resultant failed: %w", err)
		}
	}
	dxMV := partialDerivative(mMV, xVar)
	dyMV := partialDerivative(mMV, yVar)
	dx := polyMVStringOrZero(dxMV)
	dyText := polyMVStringOrZero(dyMV)
	lines := []string{
		"source = The Concrete Tetrahedron Theorem 6.1 lines 4719-4741; Puiseux/Newton polygon lines 4805-4898; branch-resultant lines 5000-5008",
		"polynomial = " + m.String(),
		fmt.Sprintf("degree_y = %d", m.Degree()),
		"algebraic_extension = K(" + xVar + ")[" + yVar + "]/<m(" + xVar + "," + yVar + ")>",
		"derivation = D(" + xVar + ")=1, D(" + yVar + ")=-(D_" + xVar + "m)/(D_" + yVar + "m)",
		"D_x_m = " + dx,
		"D_y_m = " + dyText,
		"branch_point_polynomial = Res_" + yVar + "(m,D_" + yVar + "m) = " + branch,
		"dfinite_theorem = every branch with a formal power-series expansion satisfies a nonzero linear differential equation of order at most degree_y over K(" + xVar + ")",
	}
	if ode, ok := algebraicQuadraticDFiniteEquation(m, xVar, yVar); ok {
		lines = append(lines, "quadratic_dfinite_equation = "+ode)
	} else {
		lines = append(lines, "quadratic_dfinite_equation = unavailable (degree_y is not two or coefficients are not suitable for the quadratic eliminator)")
	}
	return strings.Join(lines, "\n"), nil
}

// AlgebraicToDFiniteString derives the explicit D-finite equation when this
// implementation can eliminate the algebraic generator exactly.
func AlgebraicToDFiniteString(polyRaw, xRaw, yRaw string) (string, error) {
	xVar := normalizeStandaloneVariable(xRaw, "x")
	yVar := normalizeStandaloneVariable(yRaw, "y")
	m, _, err := parseAlgebraicSeriesPolynomial(polyRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	ode, ok := algebraicQuadraticDFiniteEquation(m, xVar, yVar)
	if !ok {
		return strings.Join([]string{
			"source = The Concrete Tetrahedron Theorem 6.1 lines 4719-4741",
			"polynomial = " + m.String(),
			"result = no explicit equation returned by the current exact eliminator",
			"reason = theorem guarantees a D-finite equation, but this command currently emits computed equations only for quadratic algebraic equations where y' reduces linearly in the basis {1,y}",
		}, "\n"), nil
	}
	return strings.Join([]string{
		"source = The Concrete Tetrahedron Theorem 6.1 lines 4719-4741",
		"polynomial = " + m.String(),
		"method = reduce y' in K(" + xVar + ")[" + yVar + "]/<m> and clear denominators",
		"dfinite_equation = " + ode,
	}, "\n"), nil
}

// AlgebraicClosureDataString emits the resultant closure formulas from
// Theorem 6.3 for algebraic power series.
func AlgebraicClosureDataString(topicRaw ...string) (string, error) {
	topic := "all"
	if len(topicRaw) > 0 && strings.TrimSpace(topicRaw[0]) != "" {
		topic = strings.ToLower(strings.TrimSpace(topicRaw[0]))
	}
	formulas := map[string]string{
		"derivative":   "derivative = if p(x,z)=0 annihilates a(x), then a'(x) is annihilated by Res_z(p(x,z), D_x p(x,z) + y*D_z p(x,z))",
		"inverse":      "inverse = if a(0)!=0, then 1/a(x) is annihilated by Res_z(p(x,z), y*z - 1)",
		"sum":          "sum = a(x)+b(x) is annihilated by Res_z(p(x,y-z), q(x,z))",
		"product":      "product = a(x)*b(x) is annihilated by Res_z(z^deg_y(p)*p(x,y/z), q(x,z))",
		"composition":  "composition = if b(0)=0, then a(b(x)) is annihilated by Res_z(p(z,y), q(x,z))",
		"partial_sum":  "partial_sums = if m(x,y) annihilates a(x), then m(x,(1-x)*y) annihilates a(x)/(1-x), the OGF of cumulative sums",
		"branchpoints": "branch_points = roots of Res_y(m(x,y), D_y m(x,y)) mark possible algebraic-function branch singularities",
	}
	keys := []string{"derivative", "inverse", "sum", "product", "composition", "partial_sum", "branchpoints"}
	if topic == "all" || topic == "closure" || topic == "closures" {
		lines := []string{"source = The Concrete Tetrahedron Theorem 6.3 lines 4906-4943 and branch-resultant lines 5000-5008"}
		for _, key := range keys {
			lines = append(lines, formulas[key])
		}
		return strings.Join(lines, "\n"), nil
	}
	if formula, ok := formulas[topic]; ok {
		return "source = The Concrete Tetrahedron Theorem 6.3 lines 4906-4943\n" + formula, nil
	}
	return "", fmt.Errorf("unknown algebraic_closure_data topic %q", topic)
}

// PuiseuxNewtonString computes the Newton polygon leading-exponent data for
// m(x,y)=0 at x=0.
func PuiseuxNewtonString(polyRaw, xRaw, yRaw string) (string, error) {
	xVar := normalizeStandaloneVariable(xRaw, "x")
	yVar := normalizeStandaloneVariable(yRaw, "y")
	_, mMV, err := parseAlgebraicSeriesPolynomial(polyRaw, xVar, yVar)
	if err != nil {
		return "", err
	}
	points, err := algebraicNewtonPoints(mMV, xVar, yVar)
	if err != nil {
		return "", err
	}
	hull := algebraicLowerHull(points)
	lines := []string{
		"source = The Concrete Tetrahedron Puiseux/Newton polygon construction lines 4805-4898",
		"polynomial = " + mMV.String(),
		"points = " + algebraicNewtonPointsString(points),
		"lower_hull = " + algebraicNewtonPointsString(hull),
	}
	if len(hull) < 2 {
		lines = append(lines, "result = no non-vertical Newton polygon edge found")
		return strings.Join(lines, "\n"), nil
	}
	for idx := 0; idx < len(hull)-1; idx++ {
		left, right := hull[idx], hull[idx+1]
		di := right.I - left.I
		dj := right.J - left.J
		if di == 0 {
			continue
		}
		alpha := new(big.Rat).SetFrac(big.NewInt(int64(-dj)), big.NewInt(int64(di)))
		edgeTerms := algebraicEdgeTerms(points, alpha)
		lines = append(lines,
			fmt.Sprintf("edge_%d = (%d,%d)-(%d,%d)", idx+1, left.I, left.J, right.I, right.J),
			"edge_"+strconv.Itoa(idx+1)+"_alpha = "+algorithmHyperFormatRat(alpha),
			"edge_"+strconv.Itoa(idx+1)+"_initial_equation = "+algebraicInitialEquation(edgeTerms),
		)
	}
	lines = append(lines, "interpretation = candidate leading Puiseux terms are a*x^alpha where a solves the corresponding initial equation")
	return strings.Join(lines, "\n"), nil
}

type algebraicNewtonPoint struct {
	I     int
	J     int
	Coeff *RationalFunc
}

func parseAlgebraicSeriesPolynomial(polyRaw, xVar, yVar string) (*PolyOverField, *PolyMV, error) {
	p, err := parseStandalonePoly(polyRaw, yVar)
	if err != nil {
		return nil, nil, fmt.Errorf("algebraic polynomial must be polynomial in %s with coefficients in %s: %w", yVar, xVar, err)
	}
	rf, _, err := parseStandaloneRational(polyRaw, yVar)
	if err != nil || rf == nil || rf.Den == nil || !rf.Den.IsOne() {
		return nil, nil, fmt.Errorf("algebraic polynomial must be a polynomial, not a rational expression")
	}
	return normalizePolyOverFieldInput(p), rf.Num, nil
}

func algebraicQuadraticDFiniteEquation(m *PolyOverField, xVar, yVar string) (string, bool) {
	m = normalizePolyOverFieldInput(m)
	if m == nil || m.Degree() != 2 {
		return "", false
	}
	A := getCoefficientForNonlinear(m, 2).Simplify()
	B := getCoefficientForNonlinear(m, 1).Simplify()
	C := getCoefficientForNonlinear(m, 0).Simplify()
	if A == nil || A.IsZero() {
		return "", false
	}
	Ap, Bp, Cp := A.Differentiate().Simplify(), B.Differentiate().Simplify(), C.Differentiate().Simplify()
	N1 := Bp.Sub(Ap.Mul(B).Div(A)).Simplify()
	N0 := Cp.Sub(Ap.Mul(C).Div(A)).Simplify()
	det := A.Mul(C).Mul(NewRationalConst(big.NewRat(4, 1))).Sub(B.Mul(B)).Simplify()
	if det == nil || det.IsZero() {
		return "", false
	}
	p := B.Neg().Mul(N1).Add(A.Mul(N0).Mul(NewRationalConst(big.NewRat(2, 1)))).Div(det).Simplify()
	q := B.Mul(N0).Sub(C.Mul(N1).Mul(NewRationalConst(big.NewRat(2, 1)))).Div(det).Simplify()
	common := polyOne
	for _, r := range []*RationalFunc{p, q} {
		if r != nil && r.Den != nil && !r.Den.IsZero() {
			common = common.Mul(r.Den)
		}
	}
	yPrimeCoeff := NewRationalFunc(common, polyOne).Simplify()
	yCoeff := p.Neg().Mul(yPrimeCoeff).Simplify()
	constCoeff := q.Neg().Mul(yPrimeCoeff).Simplify()
	return fmt.Sprintf("(%s)*D_%s(%s) + (%s)*%s + (%s) = 0", yPrimeCoeff.String(), xVar, yVar, yCoeff.String(), yVar, constCoeff.String()), true
}

func algebraicNewtonPoints(p *PolyMV, xVar, yVar string) ([]algebraicNewtonPoint, error) {
	pof, err := polyMVToPolyOverFieldByVar(p, yVar)
	if err != nil {
		return nil, err
	}
	var points []algebraicNewtonPoint
	addCoeff := func(i int, coeff *RationalFunc) error {
		if coeff == nil || coeff.IsZero() {
			return nil
		}
		if coeff.Den == nil || !coeff.Den.IsOne() {
			return fmt.Errorf("newton polygon requires polynomial coefficients in %s", xVar)
		}
		j, lead, ok := algebraicLowestXTerm(coeff.Num, xVar)
		if !ok {
			return nil
		}
		points = append(points, algebraicNewtonPoint{I: i, J: j, Coeff: lead})
		return nil
	}
	if err := addCoeff(0, pof.Const); err != nil {
		return nil, err
	}
	for t := pof.Head; t != nil; t = t.Next {
		if err := addCoeff(t.Exp, t.Coeff); err != nil {
			return nil, err
		}
	}
	if len(points) == 0 {
		return nil, fmt.Errorf("newton polygon requires a nonzero polynomial")
	}
	sort.Slice(points, func(i, j int) bool {
		if points[i].I == points[j].I {
			return points[i].J < points[j].J
		}
		return points[i].I < points[j].I
	})
	return points, nil
}

func algebraicLowestXTerm(p *PolyMV, xVar string) (int, *RationalFunc, bool) {
	if p == nil || p.IsZero() {
		return 0, rationalZero, false
	}
	pof, err := polyMVToPolyOverFieldByVar(p, xVar)
	if err != nil {
		if !polyMVDependsOnVar(p, xVar) {
			return 0, NewRationalFunc(p, polyOne), true
		}
		return 0, nil, false
	}
	bestExp := -1
	var bestCoeff *RationalFunc
	if pof.Const != nil && !pof.Const.IsZero() {
		bestExp, bestCoeff = 0, pof.Const
	}
	for t := pof.Head; t != nil; t = t.Next {
		if t.Coeff == nil || t.Coeff.IsZero() {
			continue
		}
		if bestExp < 0 || t.Exp < bestExp {
			bestExp, bestCoeff = t.Exp, t.Coeff
		}
	}
	if bestExp < 0 {
		return 0, rationalZero, false
	}
	return bestExp, bestCoeff.Simplify(), true
}

func algebraicLowerHull(points []algebraicNewtonPoint) []algebraicNewtonPoint {
	if len(points) <= 2 {
		return append([]algebraicNewtonPoint(nil), points...)
	}
	var hull []algebraicNewtonPoint
	for _, p := range points {
		for len(hull) >= 2 {
			o, a := hull[len(hull)-2], hull[len(hull)-1]
			cross := (a.I-o.I)*(p.J-o.J) - (a.J-o.J)*(p.I-o.I)
			if cross <= 0 {
				hull = hull[:len(hull)-1]
				continue
			}
			break
		}
		hull = append(hull, p)
	}
	return hull
}

func algebraicEdgeTerms(points []algebraicNewtonPoint, alpha *big.Rat) []algebraicNewtonPoint {
	var minVal *big.Rat
	for _, p := range points {
		val := new(big.Rat).Add(big.NewRat(int64(p.J), 1), new(big.Rat).Mul(alpha, big.NewRat(int64(p.I), 1)))
		if minVal == nil || val.Cmp(minVal) < 0 {
			minVal = val
		}
	}
	var out []algebraicNewtonPoint
	for _, p := range points {
		val := new(big.Rat).Add(big.NewRat(int64(p.J), 1), new(big.Rat).Mul(alpha, big.NewRat(int64(p.I), 1)))
		if val.Cmp(minVal) == 0 {
			out = append(out, p)
		}
	}
	return out
}

func algebraicInitialEquation(points []algebraicNewtonPoint) string {
	var pieces []string
	for _, p := range points {
		term := p.Coeff.String()
		if p.I > 0 {
			term += "*a"
			if p.I > 1 {
				term += "^" + fmt.Sprint(p.I)
			}
		}
		pieces = append(pieces, term)
	}
	if len(pieces) == 0 {
		return "0 = 0"
	}
	return strings.Join(pieces, " + ") + " = 0"
}

func algebraicNewtonPointsString(points []algebraicNewtonPoint) string {
	if len(points) == 0 {
		return "[]"
	}
	parts := make([]string, len(points))
	for i, p := range points {
		parts[i] = fmt.Sprintf("(%d,%d)", p.I, p.J)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func polyMVStringOrZero(p *PolyMV) string {
	if p == nil || p.IsZero() {
		return "0"
	}
	return p.String()
}
