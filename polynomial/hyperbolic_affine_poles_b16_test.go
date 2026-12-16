package polynomial

// Hyperbolic partners of the rational-cofactor trig route (RUBI batch 16, section 6.2.2:
// cosh(c+d*x)/(a+b*x^3) and the other rows whose denominators are binomials or
// products of an affine factor and a quadratic or cubic binomial). The circular route
// (integrate_rational_affine_trig.go, integrate_rational_trig_poles.go) answers these
// with Si/Ci; for sinh and cosh the same partial-fraction / principal-part computation
// ends in Shi/Chi (DLMF 6.2.15-6.2.16). The tests below check the new recurrences
// against hand-derived identities by complex automatic differentiation, then the RUBI
// rows themselves, then whole families of variations.

import (
	"math/cmplx"
	"os"
	"strconv"
	"strings"
	"testing"

	"ferratica/ast"
)

// The 21 rows of TestRubiHyperbolicFunctions62HyperbolicCosine62Parametric (params a, b, c, d)
// that returned Undecided before this route accepted sinh and cosh.
var hyperbolicAffinePoleRubiRows = []struct {
	line      int
	integrand string
	expected  string
}{
	{line: 61, integrand: "cosh(c+d*x)/(x*(a+b*x^2))", expected: `Chi(d*x)*cosh(c)/a-1/2*Chi(d*x+d*sqrt(-a)/sqrt(b))*cosh(c-d*sqrt(-a)/sqrt(b))/a-1/2*Chi(-d*x+d*sqrt(-a)/sqrt(b))*cosh(c+d*sqrt(-a)/sqrt(b))/a+Shi(d*x)*sinh(c)/a-1/2*Shi(d*x+d*sqrt(-a)/sqrt(b))*sinh(c-d*sqrt(-a)/sqrt(b))/a+1/2*Shi(-d*x+d*sqrt(-a)/sqrt(b))*sinh(c+d*sqrt(-a)/sqrt(b))/a`},
	{line: 70, integrand: "cosh(c+d*x)/(x^2*(a+b*x^2)^2)", expected: `-cosh(c+d*x)/(a^2*x)+d*cosh(c)*Shi(d*x)/a^2-1/4*d*cosh(c+d*sqrt(-a)/sqrt(b))*Shi(-d*x+d*sqrt(-a)/sqrt(b))/a^2+1/4*d*cosh(c-d*sqrt(-a)/sqrt(b))*Shi(d*x+d*sqrt(-a)/sqrt(b))/a^2+d*Chi(d*x)*sinh(c)/a^2+1/4*d*Chi(d*x+d*sqrt(-a)/sqrt(b))*sinh(c-d*sqrt(-a)/sqrt(b))/a^2+1/4*d*Chi(-d*x+d*sqrt(-a)/sqrt(b))*sinh(c+d*sqrt(-a)/sqrt(b))/a^2+3/4*Chi(d*x+d*sqrt(-a)/sqrt(b))*cosh(c-d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(5/2)-3/4*Chi(-d*x+d*sqrt(-a)/sqrt(b))*cosh(c+d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(5/2)+3/4*Shi(d*x+d*sqrt(-a)/sqrt(b))*sinh(c-d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(5/2)+3/4*Shi(-d*x+d*sqrt(-a)/sqrt(b))*sinh(c+d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(5/2)+1/4*cosh(c+d*x)*sqrt(b)/(a^2*(sqrt(-a)-x*sqrt(b)))-1/4*cosh(c+d*x)*sqrt(b)/(a^2*(sqrt(-a)+x*sqrt(b)))`},
	{line: 77, integrand: "cosh(c+d*x)/(x^3*(a+b*x^2)^3)", expected: `-3*b*Chi(d*x)*cosh(c)/a^4+1/2*d^2*Chi(d*x)*cosh(c)/a^3-1/2*cosh(c+d*x)/(a^3*x^2)-1/4*b*cosh(c+d*x)/(a^2*(a+b*x^2)^2)-b*cosh(c+d*x)/(a^3*(a+b*x^2))+3/2*b*Chi(d*x+d*sqrt(-a)/sqrt(b))*cosh(c-d*sqrt(-a)/sqrt(b))/a^4-1/16*d^2*Chi(d*x+d*sqrt(-a)/sqrt(b))*cosh(c-d*sqrt(-a)/sqrt(b))/a^3+3/2*b*Chi(-d*x+d*sqrt(-a)/sqrt(b))*cosh(c+d*sqrt(-a)/sqrt(b))/a^4-1/16*d^2*Chi(-d*x+d*sqrt(-a)/sqrt(b))*cosh(c+d*sqrt(-a)/sqrt(b))/a^3-3*b*Shi(d*x)*sinh(c)/a^4+1/2*d^2*Shi(d*x)*sinh(c)/a^3-1/2*d*sinh(c+d*x)/(a^3*x)+3/2*b*Shi(d*x+d*sqrt(-a)/sqrt(b))*sinh(c-d*sqrt(-a)/sqrt(b))/a^4-1/16*d^2*Shi(d*x+d*sqrt(-a)/sqrt(b))*sinh(c-d*sqrt(-a)/sqrt(b))/a^3-3/2*b*Shi(-d*x+d*sqrt(-a)/sqrt(b))*sinh(c+d*sqrt(-a)/sqrt(b))/a^4+1/16*d^2*Shi(-d*x+d*sqrt(-a)/sqrt(b))*sinh(c+d*sqrt(-a)/sqrt(b))/a^3+9/16*d*cosh(c+d*sqrt(-a)/sqrt(b))*Shi(-d*x+d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(7/2)+9/16*d*cosh(c-d*sqrt(-a)/sqrt(b))*Shi(d*x+d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(7/2)+9/16*d*Chi(d*x+d*sqrt(-a)/sqrt(b))*sinh(c-d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(7/2)-9/16*d*Chi(-d*x+d*sqrt(-a)/sqrt(b))*sinh(c+d*sqrt(-a)/sqrt(b))*sqrt(b)/(-a)^(7/2)-1/16*d*sinh(c+d*x)*sqrt(b)/(a^3*(sqrt(-a)-x*sqrt(b)))+1/16*d*sinh(c+d*x)*sqrt(b)/(a^3*(sqrt(-a)+x*sqrt(b)))`},
	{line: 93, integrand: "x^4*cosh(c+d*x)/(a+b*x^3)", expected: `1/3*a^(2/3)*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/b^(5/3)+1/3*(-1)^(2/3)*a^(2/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/b^(5/3)-1/3*(-1)^(1/3)*a^(2/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/b^(5/3)-cosh(c+d*x)/(b*d^2)+1/3*a^(2/3)*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/b^(5/3)-1/3*(-1)^(2/3)*a^(2/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/b^(5/3)-1/3*(-1)^(1/3)*a^(2/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/b^(5/3)+x*sinh(c+d*x)/(b*d)`},
	{line: 94, integrand: "x^3*cosh(c+d*x)/(a+b*x^3)", expected: `-1/3*a^(1/3)*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/b^(4/3)+1/3*(-1)^(1/3)*a^(1/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/b^(4/3)-1/3*(-1)^(2/3)*a^(1/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/b^(4/3)-1/3*a^(1/3)*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/b^(4/3)-1/3*(-1)^(1/3)*a^(1/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/b^(4/3)-1/3*(-1)^(2/3)*a^(1/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/b^(4/3)+sinh(c+d*x)/(b*d)`},
	{line: 95, integrand: "x^2*cosh(c+d*x)/(a+b*x^3)", expected: `1/3*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/b+1/3*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/b+1/3*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/b+1/3*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/b-1/3*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/b+1/3*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/b`},
	{line: 96, integrand: "x*cosh(c+d*x)/(a+b*x^3)", expected: `-1/3*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(2/3))-1/3*(-1)^(2/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(2/3))+1/3*(-1)^(1/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(2/3))-1/3*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(2/3))+1/3*(-1)^(2/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(2/3))+1/3*(-1)^(1/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(2/3))`},
	{line: 97, integrand: "cosh(c+d*x)/(a+b*x^3)", expected: `1/3*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(1/3))-1/3*(-1)^(1/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(1/3))+1/3*(-1)^(2/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(1/3))+1/3*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(1/3))+1/3*(-1)^(1/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(1/3))+1/3*(-1)^(2/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(1/3))`},
	{line: 98, integrand: "cosh(c+d*x)/(x*(a+b*x^3))", expected: `Chi(d*x)*cosh(c)/a-1/3*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/a-1/3*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a-1/3*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a+Shi(d*x)*sinh(c)/a-1/3*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/a+1/3*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a-1/3*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a`},
	{line: 99, integrand: "cosh(c+d*x)/(x^2*(a+b*x^3))", expected: `1/3*b^(1/3)*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/a^(4/3)+1/3*(-1)^(2/3)*b^(1/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a^(4/3)-1/3*(-1)^(1/3)*b^(1/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a^(4/3)-cosh(c+d*x)/(a*x)+d*cosh(c)*Shi(d*x)/a+d*Chi(d*x)*sinh(c)/a+1/3*b^(1/3)*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/a^(4/3)-1/3*(-1)^(2/3)*b^(1/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a^(4/3)-1/3*(-1)^(1/3)*b^(1/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a^(4/3)`},
	{line: 100, integrand: "cosh(c+d*x)/(x^3*(a+b*x^3))", expected: `1/2*d^2*Chi(d*x)*cosh(c)/a-1/3*b^(2/3)*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/a^(5/3)+1/3*(-1)^(1/3)*b^(2/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a^(5/3)-1/3*(-1)^(2/3)*b^(2/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a^(5/3)-1/2*cosh(c+d*x)/(a*x^2)+1/2*d^2*Shi(d*x)*sinh(c)/a-1/3*b^(2/3)*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/a^(5/3)-1/3*(-1)^(1/3)*b^(2/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a^(5/3)-1/3*(-1)^(2/3)*b^(2/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a^(5/3)-1/2*d*sinh(c+d*x)/(a*x)`},
	{line: 101, integrand: "x^3*cosh(c+d*x)/(a+b*x^3)^2", expected: `1/9*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))-1/9*(-1)^(1/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))+1/9*(-1)^(2/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))-1/3*x*cosh(c+d*x)/(b*(a+b*x^3))+1/9*(-1)^(2/3)*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^(1/3)*b^(5/3))-1/9*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^(1/3)*b^(5/3))+1/9*(-1)^(1/3)*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^(1/3)*b^(5/3))-1/9*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(5/3))+1/9*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))-1/9*(-1)^(2/3)*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(5/3))+1/9*(-1)^(1/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))+1/9*(-1)^(1/3)*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(5/3))+1/9*(-1)^(2/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))`},
	{line: 102, integrand: "x^2*cosh(c+d*x)/(a+b*x^3)^2", expected: `-1/3*cosh(c+d*x)/(b*(a+b*x^3))+1/9*(-1)^(1/3)*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^(2/3)*b^(4/3))+1/9*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^(2/3)*b^(4/3))+1/9*(-1)^(2/3)*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^(2/3)*b^(4/3))+1/9*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))-1/9*(-1)^(1/3)*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))+1/9*(-1)^(2/3)*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(4/3))`},
	{line: 103, integrand: "x*cosh(c+d*x)/(a+b*x^3)^2", expected: `-1/9*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))-1/9*(-1)^(2/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))+1/9*(-1)^(1/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))+1/3*cosh(c+d*x)/(a*b*x)-1/3*cosh(c+d*x)/(b*x*(a+b*x^3))+1/9*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a*b)-1/9*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a*b)-1/9*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a*b)-1/9*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a*b)-1/9*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))-1/9*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a*b)+1/9*(-1)^(2/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))-1/9*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a*b)+1/9*(-1)^(1/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))`},
	{line: 104, integrand: "cosh(c+d*x)/(a+b*x^3)^2", expected: `2/9*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))-2/9*(-1)^(1/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))+2/9*(-1)^(2/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))+1/3*cosh(c+d*x)/(a*b*x^2)-1/3*cosh(c+d*x)/(b*x^2*(a+b*x^3))-1/9*(-1)^(2/3)*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^(4/3)*b^(2/3))+1/9*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^(4/3)*b^(2/3))-1/9*(-1)^(1/3)*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^(4/3)*b^(2/3))+1/9*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))+2/9*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))+1/9*(-1)^(2/3)*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))+2/9*(-1)^(1/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))-1/9*(-1)^(1/3)*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(2/3))+2/9*(-1)^(2/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))`},
	{line: 105, integrand: "cosh(c+d*x)/(x*(a+b*x^3)^2)", expected: `Chi(d*x)*cosh(c)/a^2-1/3*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/a^2-1/3*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a^2-1/3*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a^2+1/3*cosh(c+d*x)/(a*b*x^3)-1/3*cosh(c+d*x)/(b*x^3*(a+b*x^3))-1/9*(-1)^(1/3)*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^(5/3)*b^(1/3))-1/9*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^(5/3)*b^(1/3))-1/9*(-1)^(2/3)*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^(5/3)*b^(1/3))+Shi(d*x)*sinh(c)/a^2-1/9*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))-1/3*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/a^2+1/9*(-1)^(1/3)*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))+1/3*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/a^2-1/9*(-1)^(2/3)*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(1/3))-1/3*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/a^2`},
	{line: 106, integrand: "x^5*cosh(c+d*x)/(a+b*x^3)^3", expected: `-1/54*d^2*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(8/3))-1/54*(-1)^(2/3)*d^2*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(8/3))+1/54*(-1)^(1/3)*d^2*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(8/3))-1/6*x^3*cosh(c+d*x)/(b*(a+b*x^3)^2)-1/6*cosh(c+d*x)/(b^2*(a+b*x^3))+2/27*(-1)^(1/3)*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^(2/3)*b^(7/3))+2/27*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^(2/3)*b^(7/3))+2/27*(-1)^(2/3)*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^(2/3)*b^(7/3))+2/27*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))-1/54*d^2*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(8/3))-2/27*(-1)^(1/3)*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))+1/54*(-1)^(2/3)*d^2*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(8/3))+2/27*(-1)^(2/3)*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))+1/54*(-1)^(1/3)*d^2*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(1/3)*b^(8/3))-1/18*d*x*sinh(c+d*x)/(b^2*(a+b*x^3))`},
	{line: 107, integrand: "x^4*cosh(c+d*x)/(a+b*x^3)^3", expected: `-1/27*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/54*d^2*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))-1/27*(-1)^(2/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))-1/54*(-1)^(1/3)*d^2*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))+1/27*(-1)^(1/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/54*(-1)^(2/3)*d^2*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))+1/9*cosh(c+d*x)/(a*b^2*x)-1/6*x^2*cosh(c+d*x)/(b*(a+b*x^3)^2)-1/9*cosh(c+d*x)/(b^2*x*(a+b*x^3))+1/27*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a*b^2)-1/27*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a*b^2)-1/27*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a*b^2)-1/27*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a*b^2)-1/27*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/54*d^2*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))-1/27*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a*b^2)+1/27*(-1)^(2/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/54*(-1)^(1/3)*d^2*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))-1/27*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a*b^2)+1/27*(-1)^(1/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/54*(-1)^(2/3)*d^2*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(2/3)*b^(7/3))-1/18*d*sinh(c+d*x)/(b^2*(a+b*x^3))`},
	{line: 108, integrand: "x^3*cosh(c+d*x)/(a+b*x^3)^3", expected: `1/27*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*d^2*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a*b^2)-1/27*(-1)^(1/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*d^2*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a*b^2)+1/27*(-1)^(2/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*d^2*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a*b^2)+1/18*cosh(c+d*x)/(a*b^2*x^2)-1/6*x*cosh(c+d*x)/(b*(a+b*x^3)^2)-1/18*cosh(c+d*x)/(b^2*x^2*(a+b*x^3))+1/27*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*d^2*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a*b^2)+1/27*(-1)^(1/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))+1/54*d^2*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a*b^2)+1/27*(-1)^(2/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*d^2*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a*b^2)+1/18*d*sinh(c+d*x)/(a*b^2*x)-1/18*d*sinh(c+d*x)/(b^2*x*(a+b*x^3))`},
	{line: 109, integrand: "x^2*cosh(c+d*x)/(a+b*x^3)^3", expected: `1/54*d^2*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/54*(-1)^(2/3)*d^2*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))-1/54*(-1)^(1/3)*d^2*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))-1/6*cosh(c+d*x)/(b*(a+b*x^3)^2)+1/27*(-1)^(1/3)*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^(5/3)*b^(4/3))+1/27*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^(5/3)*b^(4/3))+1/27*(-1)^(2/3)*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^(5/3)*b^(4/3))+1/27*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))+1/54*d^2*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))-1/27*(-1)^(1/3)*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*(-1)^(2/3)*d^2*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/27*(-1)^(2/3)*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/54*(-1)^(1/3)*d^2*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(4/3)*b^(5/3))+1/18*d*sinh(c+d*x)/(a*b^2*x^2)-1/18*d*sinh(c+d*x)/(b^2*x^2*(a+b*x^3))`},
	{line: 110, integrand: "x*cosh(c+d*x)/(a+b*x^3)^3", expected: `-2/27*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(7/3)*b^(2/3))-1/54*d^2*Chi(a^(1/3)*d/b^(1/3)+d*x)*cosh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-2/27*(-1)^(2/3)*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(7/3)*b^(2/3))+1/54*(-1)^(1/3)*d^2*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))+2/27*(-1)^(1/3)*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(7/3)*b^(2/3))-1/54*(-1)^(2/3)*d^2*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-1/18*cosh(c+d*x)/(a*b^2*x^4)+2/9*cosh(c+d*x)/(a^2*b*x)-1/6*cosh(c+d*x)/(b*x*(a+b*x^3)^2)+1/18*cosh(c+d*x)/(b^2*x^4*(a+b*x^3))+2/27*d*cosh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)/(a^2*b)-2/27*d*cosh(c-a^(1/3)*d/b^(1/3))*Shi(a^(1/3)*d/b^(1/3)+d*x)/(a^2*b)-2/27*d*cosh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)/(a^2*b)-2/27*d*Chi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^2*b)-2/27*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(7/3)*b^(2/3))-1/54*d^2*Shi(a^(1/3)*d/b^(1/3)+d*x)*sinh(c-a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-2/27*d*Chi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^2*b)+2/27*(-1)^(2/3)*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(7/3)*b^(2/3))-1/54*(-1)^(1/3)*d^2*Shi((-1)^(1/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c+(-1)^(1/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))-2/27*d*Chi(-(-1)^(2/3)*a^(1/3)*d/b^(1/3)-d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^2*b)+2/27*(-1)^(1/3)*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(7/3)*b^(2/3))-1/54*(-1)^(2/3)*d^2*Shi((-1)^(2/3)*a^(1/3)*d/b^(1/3)+d*x)*sinh(c-(-1)^(2/3)*a^(1/3)*d/b^(1/3))/(a^(5/3)*b^(4/3))+1/18*d*sinh(c+d*x)/(a*b^2*x^3)-1/18*d*sinh(c+d*x)/(b^2*x^3*(a+b*x^3))`},
}

// TestHyperbolicAffinePoleRubiRowsRoute is the cheap half: the route itself (milliseconds
// per row) answers every row, the complex-AD certificate accepts the answer and rejects a
// 1% rescaling. The expensive comparison with RUBI's printed answers follows below.
func TestHyperbolicAffinePoleRubiRowsRoute(t *testing.T) {
	for _, row := range hyperbolicAffinePoleRubiRows {
		row := row
		t.Run("line_"+strconv.Itoa(row.line), func(t *testing.T) {
			answer, ok := rationalAffineTrigPrimitive(mustParseExpr(t, row.integrand), "x")
			if !ok {
				t.Fatalf("rationalAffineTrigPrimitive declined %s", row.integrand)
			}
			hyperbolicCheckAnswer(t, row.integrand, answer)
		})
	}
}

// The comparison with RUBI's reference answers (RubiResultEquivalent) costs 2 to 100 s per
// row, dominated by the equivalence check and not by the route, so the rows are split over
// several top-level tests of 70 to 190 s each for the shard gate to balance.
func hyperbolicAffinePoleRubiRowsCheck(t *testing.T, lines ...int) {
	// RubiResultEquivalent spends 2 to 16 s per row on these answers (about 12 minutes in all); the
	// route itself is covered on every row by TestHyperbolicAffinePoleRubiRowsRoute in milliseconds.
	if os.Getenv("BL_SLOW_TESTS") == "" {
		t.Skip("set BL_SLOW_TESTS=1 to compare the printed answers with RUBI's")
	}
	t.Helper()
	params := []string{"a", "b", "c", "d"}
	for _, line := range lines {
		var found bool
		for _, row := range hyperbolicAffinePoleRubiRows {
			if row.line != line {
				continue
			}
			found = true
			row := row
			t.Run("line_"+strconv.Itoa(row.line), func(t *testing.T) {
				answer, err := IntegrateStringWithParams(row.integrand, "x", params)
				if err != nil {
					t.Fatalf("%s: %v", row.integrand, err)
				}
				if IsNoElementaryAnswerOutput(answer) {
					t.Fatalf("%s: no answer (%s)", row.integrand, answer)
				}
				if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
					t.Fatalf("%s: not equivalent to the reference\nanswer: %s\nexpected: %s", row.integrand, answer, row.expected)
				}
			})
		}
		if !found {
			t.Fatalf("line %d is not in the table", line)
		}
	}
}

func TestHyperbolicAffinePoleRubiRowsSimplePoles(t *testing.T) {
	hyperbolicAffinePoleRubiRowsCheck(t, 61, 70, 77, 93, 94, 95, 96, 97, 98, 99, 100)
}

func TestHyperbolicAffinePoleRubiRowsSquaredCubic(t *testing.T) {
	hyperbolicAffinePoleRubiRowsCheck(t, 101, 102, 103, 104)
}

func TestHyperbolicAffinePoleRubiRowsCubedCubicA(t *testing.T) {
	hyperbolicAffinePoleRubiRowsCheck(t, 105, 106, 107)
}

func TestHyperbolicAffinePoleRubiRowsCubedCubicB(t *testing.T) {
	hyperbolicAffinePoleRubiRowsCheck(t, 108, 109)
}

func TestHyperbolicAffinePoleRubiRowsCubedCubicC(t *testing.T) {
	hyperbolicAffinePoleRubiRowsCheck(t, 110)
}

// Every row of the table must be covered by exactly one of the groups above.
func TestHyperbolicAffinePoleRubiRowsAreGrouped(t *testing.T) {
	grouped := map[int]bool{}
	for _, line := range []int{61, 70, 77, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110} {
		grouped[line] = true
	}
	if len(grouped) != len(hyperbolicAffinePoleRubiRows) {
		t.Fatalf("%d grouped lines, %d table rows", len(grouped), len(hyperbolicAffinePoleRubiRows))
	}
	for _, row := range hyperbolicAffinePoleRubiRows {
		if !grouped[row.line] {
			t.Errorf("line %d is in no group", row.line)
		}
	}
}

// hyperbolicVariationRows are whole families around the RUBI rows: sinh as well as cosh,
// numeric as well as parametric coefficients, affine, quadratic-binomial, cubic-binomial
// and mixed denominators, and repeated poles.
var hyperbolicVariationRows = []struct {
	integrand string
	params    []string
}{
	{"sinh(c+d*x)/(a+b*x^3)", []string{"a", "b", "c", "d"}},
	{"x*sinh(2*x)/(1+x^3)", nil},
	{"cosh(x)/(x*(2+3*x^2))", nil},
	{"sinh(c+d*x)/(a+b*x^2)^2", []string{"a", "b", "c", "d"}},
	{"x^4*sinh(c+d*x)/(a+b*x^2)", []string{"a", "b", "c", "d"}},
	{"cosh(c+d*x)/(a+b*x)^3", []string{"a", "b", "c", "d"}},
	{"sinh(2*x+1)/(x^2+x+1)", nil},
	{"cosh(3*x)/(x*(x+1)^2)", nil},
	{"sinh(c+d*x)/(x^2*(a+b*x^2)^2)", []string{"a", "b", "c", "d"}},
	{"cosh(c+d*x)/(x*(a+b*x^3)^2)", []string{"a", "b", "c", "d"}},
	{"x^2*sinh(c+d*x)/(a+b*x^3)^2", []string{"a", "b", "c", "d"}},
	{"(1+x^2)*cosh(x/2)/x^3", nil},
}

func TestHyperbolicAffinePoleVariations(t *testing.T) {
	for i, row := range hyperbolicVariationRows {
		row := row
		// Names carry the index, not the integrand: "/" in a subtest name splits a -run pattern.
		t.Run("row_"+strconv.Itoa(i), func(t *testing.T) {
			t.Log(row.integrand)
			// The route itself.
			direct, ok := rationalAffineTrigPrimitive(mustParseExpr(t, row.integrand), "x")
			if !ok {
				t.Fatalf("rationalAffineTrigPrimitive declined %s", row.integrand)
			}
			if !strings.Contains(direct, "Shi(") && !strings.Contains(direct, "Chi(") && !strings.Contains(direct, "sinh") && !strings.Contains(direct, "cosh") {
				t.Fatalf("answer for %s names neither Shi/Chi nor sinh/cosh: %s", row.integrand, direct)
			}
			hyperbolicCheckAnswer(t, row.integrand, direct)
			// The whole pipeline (post-failure fallback chain included).
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%s): %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(answer) {
				t.Fatalf("%s: no answer (%s)", row.integrand, answer)
			}
			hyperbolicCheckAnswer(t, row.integrand, answer)
		})
	}
}

func hyperbolicCheckAnswer(t *testing.T, integrand, answer string) {
	t.Helper()
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: answer not certified by complex AD: %+v\nanswer: %s", integrand, v, answer)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, "(101/100)*("+answer+")", "x"); v.Certifies() {
		t.Fatalf("%s: negative control (101/100)*answer was certified", integrand)
	}
}

func TestHyperbolicAffinePoleReasonNamesShiChi(t *testing.T) {
	for integrand, want := range map[string]string{
		"cosh(c+d*x)/(a+b*x^3)": "Shi/Chi",
		"sinh(2*x)/(x+1)^2":     "Shi/Chi",
		"sin(c+d*x)/(a+b*x^3)":  "Si/Ci",
	} {
		out, ok := trigRationalPartialFractionsFallbackOutcome(integrand, "x", nil, nil, nil)
		if !ok || out == nil || out.Certificate == nil || !out.Certificate.Verified {
			t.Errorf("%s: fallback declined or unverified", integrand)
			continue
		}
		reason := out.Certificate.Reason
		if !strings.Contains(reason, want) {
			t.Errorf("%s: reason %q does not name %s", integrand, reason, want)
		}
		if want == "Si/Ci" && strings.Contains(reason, "Shi") {
			t.Errorf("%s: circular reason mentions Shi: %q", integrand, reason)
		}
	}
}

func TestHyperbolicAffinePoleDeclinesOutsideFamily(t *testing.T) {
	// Not this route's: a non-affine argument, a second trig factor, a radical, and a
	// cubic denominator with no explicit root form. Declining is not a verdict.
	for _, input := range []string{
		"sinh(x^2)/x", "sinh(x)*cos(x)/(1+x)", "sinh(x)*cosh(x)/(1+x)",
		"sinh(x)/sqrt(1+x)", "sinh(x)/(1+x+x^3)",
		// The field builder reads these hyperbolic cofactors as opaque symbols, so only
		// rationalTrigCofactorIsRational keeps them out (the candidates differentiate to
		// the wrong thing: sinh(x)/(1-cosh(x))^2 became cosh(x)/(cosh(x)^2-2*cosh(x)+1)).
		"sinh(x)/(1-cosh(x))^2", "cosh(x)*tanh(2*x)", "sinh(x)*(cosh(x)+sinh(x))",
		"cosh(x)*sech(2*x)", "x*sinh(x)/(a+b*cosh(x))^2", "sin(x)*tanh(x)/(1+x)", "cosh(x)*x^x",
	} {
		if answer, ok := rationalAffineTrigPrimitive(mustParseExpr(t, input), "x"); ok {
			t.Errorf("unsupported input %s produced %s", input, answer)
		}
	}
}

func TestAffineTrigRecognizerKinds(t *testing.T) {
	for input, want := range map[string]string{
		"sin(x)": "sin", "cos(2*x+1)": "cos", "sinh(x)": "sinh", "COSH(3*x)": "cosh",
	} {
		if _, kind, ok := asAffineTrigOrHyperbolicCall(mustParseExpr(t, input)); !ok || kind != want {
			t.Errorf("%s: got kind %q ok=%v, want %q", input, kind, ok, want)
		}
	}
	for _, input := range []string{"tan(x)", "tanh(x)", "exp(x)", "sech(x)", "x", "sinh(x, 2)"} {
		expr, errs := parseForRecognizerTest(input)
		if errs {
			continue
		}
		if _, kind, ok := asAffineTrigOrHyperbolicCall(expr); ok {
			t.Errorf("%s: unexpectedly recognized as %q", input, kind)
		}
	}
	// The circular recognizer shared with other routes stays circular.
	for _, input := range []string{"sinh(x)", "cosh(x)"} {
		if _, _, ok := asSinOrCosCall(mustParseExpr(t, input)); ok {
			t.Errorf("asSinOrCosCall must not accept %s", input)
		}
	}
}

func parseForRecognizerTest(input string) (ast.Expr, bool) {
	expr, err := parseStandaloneExpr(input)
	return expr, err != nil || expr == nil
}

// TestHyperbolicPolePrimitiveRecurrences differentiates the closed-form primitives of
// rationalTrigPolynomialPrimitive and rationalTrigPolePrimitive by complex automatic
// differentiation (cdEval, which carries Shi and Chi) and compares with the integrand
// kind(theta)*x^n and kind(theta)/w^m, for the circular kinds as well as sinh and cosh.
func TestHyperbolicPolePrimitiveRecurrences(t *testing.T) {
	points := []complex128{0.4 + 0.2i, -0.8 + 0.3i, 1.1 - 0.4i, 0.3 - 0.9i}
	theta := mustParseExpr(t, "1/3+2*x")
	slope := mustParseExpr(t, "2")
	check := func(t *testing.T, label string, primitive, integrand ast.Expr) {
		t.Helper()
		for _, x := range points {
			env := map[string]complex128{"x": x}
			p, errP := cdEval(primitive, "x", env)
			f, errF := cdEval(integrand, "x", env)
			if errP != nil || errF != nil {
				t.Fatalf("%s: evaluation failed at %v: %v / %v", label, x, errP, errF)
			}
			if cmplx.Abs(p.d-f.v) > 1e-9*(1+cmplx.Abs(f.v)) {
				t.Fatalf("%s: d/dx primitive = %v, integrand = %v at x = %v", label, p.d, f.v, x)
			}
			// A non-vacuity control: a 1% error in the primitive is visible.
			if cmplx.Abs(1.01*p.d-f.v) < 1e-6*(1+cmplx.Abs(f.v)) {
				t.Fatalf("%s: negative control indistinguishable at %v", label, x)
			}
		}
	}
	kinds := []string{"sin", "cos", "sinh", "cosh"}
	t.Run("polynomial", func(t *testing.T) {
		for _, kind := range kinds {
			for degree := 0; degree <= 3; degree++ {
				primitive := rationalTrigPolynomialPrimitive(kind, theta, slope, degree, "x")
				integrand := ast.NewMul(positiveIntegerPowerAST(ast.NewVariable("x"), degree), ast.NewCall(kind, cloneExprAST(theta)))
				check(t, kind+" degree "+strconv.Itoa(degree), primitive, integrand)
			}
		}
	})
	// w = 1/2+3x makes phase = 1/3 - 2*(1/2)/3 = 0, which hides errors in the phase, so
	// a second affine pole with a nonzero phase (w = 2/5+3x, phase 1/15) and a complex
	// root (w = x - (-1)^(1/3), beta = 1, phase = offset + slope*root) are tested too.
	poles := []struct{ name, w, beta, phase string }{
		{"affine, zero phase", "1/2+3*x", "3", "1/3-2*(1/2)/3"},
		{"affine, phase 1/15", "2/5+3*x", "3", "1/3-2*(2/5)/3"},
		{"complex root", "x-(-1)^(1/3)", "1", "1/3+2*((-1)^(1/3))"},
	}
	for _, pole := range poles {
		pole := pole
		t.Run(pole.name, func(t *testing.T) {
			w, beta, phase := mustParseExpr(t, pole.w), mustParseExpr(t, pole.beta), mustParseExpr(t, pole.phase)
			for _, kind := range kinds {
				for order := 1; order <= 3; order++ {
					primitive := rationalTrigPolePrimitive(kind, theta, slope, beta, phase, w, order)
					integrand := ast.NewDiv(ast.NewCall(kind, cloneExprAST(theta)), positiveIntegerPowerAST(cloneExprAST(w), order))
					check(t, kind+" order "+strconv.Itoa(order), primitive, integrand)
				}
			}
		})
	}
}
