package polynomial

import (
	"ferratica/parser"
	"fmt"
)

// integrateEulerLinearOverRoot performs the degree-one polynomial reduction
// in K(x,y), y²=A*x²+B*x+C, before changing coordinates. This also keeps
// the real atan form when A is manifestly negative.
//
// (m*x+n)/y = D[(m/A)*y] + (n-m*B/(2*A))/y.
// With s²=A, D[log(2*s*y+2*A*x+B)/s]=1/y.
// With s²=-A, D[-atan((2*A*x+B)/(2*s*y))/s]=1/y.
// These are exact identities on the original sheet; the atan formula
// requires the nonzero discriminant checked below.
func integrateEulerLinearOverRoot(r *RationalFunc, field *DifferentialField, yVar, variable, radicand string, a, b, c *RationalFunc) (string, bool) {
	if a.IsZero() || b.Mul(b).Sub(a.Mul(c).Mul(NewRationalFuncFromInt(4))).Simplify().IsZero() {
		return "", false
	}
	numerator, err := ReduceRationalFuncModuloField(r.Mul(NewRationalFunc(NewPolyVar(yVar), polyOne)).Simplify(), field)
	if err != nil || numerator == nil || polyMVDependsOnVar(numerator.Num, yVar) || polyMVDependsOnVar(numerator.Den, yVar) {
		return "", false
	}
	p := convertPolyMVToPolyOverField(numerator.Num, variable)
	d := convertPolyMVToPolyOverField(numerator.Den, variable)
	if p == nil || d == nil || d.IsZero() || p.Degree() > 1 || d.Degree() != 0 {
		return "", false
	}
	m := coeffAtPolyOverField(p, 1).Div(d.LeadingCoeff()).Div(a).Simplify()
	n := coeffAtPolyOverField(p, 0).Div(d.LeadingCoeff()).Sub(m.Mul(b).Div(NewRationalFuncFromInt(2))).Simplify()
	y := fmt.Sprintf("sqrt(%s)", radicand)
	linear := fmt.Sprintf("(2*(%s)*%s+(%s))", a.String(), variable, b.String())
	var base string
	aExpr, _ := parser.Parse(a.String())
	// This chooses presentation under the existing positive-parameter
	// convention only; both identities remain valid for complex parameters.
	if coeffManifestSign(a.String()) < 0 || manifestlyNegativeForPositiveParams(aExpr) {
		s := fmt.Sprintf("sqrt(%s)", a.Neg().String())
		base = fmt.Sprintf("(-arctan(%s/(2*%s*%s))/%s)", linear, s, y, s)
	} else {
		s := fmt.Sprintf("sqrt(%s)", a.String())
		base = fmt.Sprintf("(log(2*%s*%s+%s)/%s)", s, y, linear, s)
	}
	return fmt.Sprintf("(%s)*%s+(%s)*%s", m.String(), y, n.String(), base), true
}
