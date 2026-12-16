package polynomial

import (
	"fmt"
	"math"
	"math/big"
	"math/cmplx"
	"strings"
	"testing"
	"time"

	"ferratica/ast"
	"ferratica/parser"
)

// RUBI batch 16: the hyperbolic TANGENT charts u = tanh(theta) and u = coth(theta) of the hyperbolic
// odd-parity route (integrate_hyperbolic_odd_parity_chain.go, built by the (R,k) recursion of
// integrate_trig_tangent_chart.go with the builder flag `hyperbolic`). Wherever cosh(theta) != 0,
// sinh = u cosh and cosh^2 (1-u^2) = 1 are identities of values, so every sinh^m cosh^n of even total
// degree is u^m (1-u^2)^(-(m+n)/2), and D(tanh) = beta (1-u^2) = D(coth) (Bronstein, Symbolic
// Integration I, Lemma 3.2.2 for the chain rule).

// hyperbolicTangentChartRow is one RUBI row with its reference answer (copied from the batch-16 row
// list) and the declared parameters of its test.
type hyperbolicTangentChartRow struct {
	integrand, expected string
	params              []string
	test                string
}

var hyperbolicTangentChartRows = []hyperbolicTangentChartRow{
	{`sqrt(1+tanh(x)^2)`, `-asinh(tanh(x))+atanh(sqrt(2)*tanh(x)/sqrt(1+tanh(x)^2))*sqrt(2)`, []string{}, "HyperbolicFunctions63HyperbolicTangent632Numeric"},
	{`sqrt(-1-tanh(x)^2)`, `arctan(tanh(x)/sqrt(-1-tanh(x)^2))-arctan(sqrt(2)*tanh(x)/sqrt(-1-tanh(x)^2))*sqrt(2)`, []string{}, "HyperbolicFunctions63HyperbolicTangent632Numeric"},
	{`1/sqrt(1+tanh(x)^2)`, `atanh(sqrt(2)*tanh(x)/sqrt(1+tanh(x)^2))/sqrt(2)`, []string{}, "HyperbolicFunctions63HyperbolicTangent632Numeric"},
	{`1/sqrt(-1-tanh(x)^2)`, `arctan(sqrt(2)*tanh(x)/sqrt(-1-tanh(x)^2))/sqrt(2)`, []string{}, "HyperbolicFunctions63HyperbolicTangent632Numeric"},
	{`(1+tanh(x)^2)^(3/2)`, `-5/2*asinh(tanh(x))+2*atanh(sqrt(2)*tanh(x)/sqrt(1+tanh(x)^2))*sqrt(2)-1/2*sqrt(1+tanh(x)^2)*tanh(x)`, []string{}, "HyperbolicFunctions63HyperbolicTangent632Numeric"},
	{`(-1-tanh(x)^2)^(3/2)`, `-5/2*arctan(tanh(x)/sqrt(-1-tanh(x)^2))+2*arctan(sqrt(2)*tanh(x)/sqrt(-1-tanh(x)^2))*sqrt(2)+1/2*sqrt(-1-tanh(x)^2)*tanh(x)`, []string{}, "HyperbolicFunctions63HyperbolicTangent632Numeric"},
	{`coth(x)^2*sqrt(a+b*coth(x)^2)`, `-1/2*(a+2*b)*atanh(coth(x)*sqrt(b)/sqrt(a+b*coth(x)^2))/sqrt(b)+atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))*sqrt(a+b)-1/2*coth(x)*sqrt(a+b*coth(x)^2)`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`coth(x)^2*(a+b*coth(x)^2)^(3/2)`, `(a+b)^(3/2)*atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))-1/8*(3*a^2+12*a*b+8*b^2)*atanh(coth(x)*sqrt(b)/sqrt(a+b*coth(x)^2))/sqrt(b)-1/8*(5*a+4*b)*coth(x)*sqrt(a+b*coth(x)^2)-1/4*b*coth(x)^3*sqrt(a+b*coth(x)^2)`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`(a+b*coth(x)^2)^(3/2)`, `(a+b)^(3/2)*atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))-1/2*(3*a+2*b)*atanh(coth(x)*sqrt(b)/sqrt(a+b*coth(x)^2))*sqrt(b)-1/2*b*coth(x)*sqrt(a+b*coth(x)^2)`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`coth(x)^2/sqrt(a+b*coth(x)^2)`, `-atanh(coth(x)*sqrt(b)/sqrt(a+b*coth(x)^2))/sqrt(b)+atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))/sqrt(a+b)`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`(a+b*coth(x)^2)^(3/2)*tanh(x)^2`, `-b^(3/2)*atanh(coth(x)*sqrt(b)/sqrt(a+b*coth(x)^2))+(a+b)^(3/2)*atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))-a*sqrt(a+b*coth(x)^2)*tanh(x)`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`coth(x)^2/(a+b*coth(x)^2)^(3/2)`, `atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))/(a+b)^(3/2)-coth(x)/((a+b)*sqrt(a+b*coth(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`tanh(x)^2/(a+b*coth(x)^2)^(3/2)`, `atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))/(a+b)^(3/2)+b*tanh(x)/(a*(a+b)*sqrt(a+b*coth(x)^2))-(a+2*b)*sqrt(a+b*coth(x)^2)*tanh(x)/(a^2*(a+b))`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`coth(x)^2/(a+b*coth(x)^2)^(5/2)`, `atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))/(a+b)^(5/2)-1/3*coth(x)/((a+b)*(a+b*coth(x)^2)^(3/2))-1/3*(2*a-b)*coth(x)/(a*(a+b)^2*sqrt(a+b*coth(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`tanh(x)^2/(a+b*coth(x)^2)^(5/2)`, `atanh(coth(x)*sqrt(a+b)/sqrt(a+b*coth(x)^2))/(a+b)^(5/2)+1/3*b*tanh(x)/(a*(a+b)*(a+b*coth(x)^2)^(3/2))+1/3*b*(7*a+4*b)*tanh(x)/(a^2*(a+b)^2*sqrt(a+b*coth(x)^2))-1/3*(3*a+2*b)*(a+4*b)*sqrt(a+b*coth(x)^2)*tanh(x)/(a^3*(a+b)^2)`, []string{"a", "b"}, "HyperbolicFunctions64HyperbolicCotangent642Parametric"},
	{`sqrt(1+coth(x)^2)`, `-asinh(coth(x))+atanh(coth(x)*sqrt(2)/sqrt(1+coth(x)^2))*sqrt(2)`, []string{}, "HyperbolicFunctions64HyperbolicCotangent642Numeric"},
	{`sqrt(-1-coth(x)^2)`, `arctan(coth(x)/sqrt(-1-coth(x)^2))-arctan(coth(x)*sqrt(2)/sqrt(-1-coth(x)^2))*sqrt(2)`, []string{}, "HyperbolicFunctions64HyperbolicCotangent642Numeric"},
	{`1/sqrt(1+coth(x)^2)`, `atanh(coth(x)*sqrt(2)/sqrt(1+coth(x)^2))/sqrt(2)`, []string{}, "HyperbolicFunctions64HyperbolicCotangent642Numeric"},
	{`1/sqrt(-1-coth(x)^2)`, `arctan(coth(x)*sqrt(2)/sqrt(-1-coth(x)^2))/sqrt(2)`, []string{}, "HyperbolicFunctions64HyperbolicCotangent642Numeric"},
	{`(-1-coth(x)^2)^(3/2)`, `-5/2*arctan(coth(x)/sqrt(-1-coth(x)^2))+2*arctan(coth(x)*sqrt(2)/sqrt(-1-coth(x)^2))*sqrt(2)+1/2*coth(x)*sqrt(-1-coth(x)^2)`, []string{}, "HyperbolicFunctions64HyperbolicCotangent642Numeric"},
	{`tanh(x)^2/(a+b*sech(x)^2)^(3/2)`, `atanh(sqrt(a)*tanh(x)/sqrt(a+b-b*tanh(x)^2))/a^(3/2)-tanh(x)/(a*sqrt(a+b-b*tanh(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions65HyperbolicSecant653Parametric"},
	{`1/(a+b*sech(x)^2)^(3/2)`, `atanh(sqrt(a)*tanh(x)/sqrt(a+b-b*tanh(x)^2))/a^(3/2)-b*tanh(x)/(a*(a+b)*sqrt(a+b-b*tanh(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions65HyperbolicSecant653Parametric"},
	{`tanh(x)^4/(a+b*sech(x)^2)^(5/2)`, `atanh(sqrt(a)*tanh(x)/sqrt(a+b-b*tanh(x)^2))/a^(5/2)+1/3*(a-3*b)*tanh(x)/(a^2*b*sqrt(a+b-b*tanh(x)^2))-1/3*(a+b)*tanh(x)/(a*b*(a+b-b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions65HyperbolicSecant653Parametric"},
	{`tanh(x)^2/(a+b*sech(x)^2)^(5/2)`, `atanh(sqrt(a)*tanh(x)/sqrt(a+b-b*tanh(x)^2))/a^(5/2)-1/3*(2*a+3*b)*tanh(x)/(a^2*(a+b)*sqrt(a+b-b*tanh(x)^2))-1/3*tanh(x)/(a*(a+b-b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions65HyperbolicSecant653Parametric"},
	{`1/(a+b*sech(x)^2)^(5/2)`, `atanh(sqrt(a)*tanh(x)/sqrt(a+b-b*tanh(x)^2))/a^(5/2)-1/3*b*(5*a+3*b)*tanh(x)/(a^2*(a+b)^2*sqrt(a+b-b*tanh(x)^2))-1/3*b*tanh(x)/(a*(a+b)*(a+b-b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions65HyperbolicSecant653Parametric"},
	{`1/(a+b*sech(c+d*x)^2)^(7/2)`, `atanh(sqrt(a)*tanh(c+d*x)/sqrt(a+b-b*tanh(c+d*x)^2))/(a^(7/2)*d)-1/15*b*(33*a^2+40*a*b+15*b^2)*tanh(c+d*x)/(a^3*(a+b)^3*d*sqrt(a+b-b*tanh(c+d*x)^2))-1/5*b*tanh(c+d*x)/(a*(a+b)*d*(a+b-b*tanh(c+d*x)^2)^(5/2))-1/15*b*(9*a+5*b)*tanh(c+d*x)/(a^2*(a+b)^2*d*(a+b-b*tanh(c+d*x)^2)^(3/2))`, []string{"a", "b", "c", "d"}, "HyperbolicFunctions65HyperbolicSecant653Parametric"},
	{`1/(a+b*csch(c+d*x)^2)^(1/2)`, `atanh(coth(c+d*x)*sqrt(a)/sqrt(a+b*csch(c+d*x)^2))/(d*sqrt(a))`, []string{"a", "b", "c", "d"}, "HyperbolicFunctions66HyperbolicCosecant663Parametric"},
	{`1/(a+b*csch(c+d*x)^2)^(3/2)`, `atanh(coth(c+d*x)*sqrt(a)/sqrt(a-b+b*coth(c+d*x)^2))/(a^(3/2)*d)+b*coth(c+d*x)/(a*(a-b)*d*sqrt(a-b+b*coth(c+d*x)^2))`, []string{"a", "b", "c", "d"}, "HyperbolicFunctions66HyperbolicCosecant663Parametric"},
	{`1/(a+b*csch(c+d*x)^2)^(5/2)`, `atanh(coth(c+d*x)*sqrt(a)/sqrt(a-b+b*coth(c+d*x)^2))/(a^(5/2)*d)+1/3*b*coth(c+d*x)/(a*(a-b)*d*(a-b+b*coth(c+d*x)^2)^(3/2))+1/3*(5*a-3*b)*b*coth(c+d*x)/(a^2*(a-b)^2*d*sqrt(a-b+b*coth(c+d*x)^2))`, []string{"a", "b", "c", "d"}, "HyperbolicFunctions66HyperbolicCosecant663Parametric"},
	{`1/(a+b*csch(c+d*x)^2)^(7/2)`, `atanh(coth(c+d*x)*sqrt(a)/sqrt(a-b+b*coth(c+d*x)^2))/(a^(7/2)*d)+1/5*b*coth(c+d*x)/(a*(a-b)*d*(a-b+b*coth(c+d*x)^2)^(5/2))+1/15*(9*a-5*b)*b*coth(c+d*x)/(a^2*(a-b)^2*d*(a-b+b*coth(c+d*x)^2)^(3/2))+1/15*b*(33*a^2-40*a*b+15*b^2)*coth(c+d*x)/(a^3*(a-b)^3*d*sqrt(a-b+b*coth(c+d*x)^2))`, []string{"a", "b", "c", "d"}, "HyperbolicFunctions66HyperbolicCosecant663Parametric"},
	{`(b*coth(c+d*x)^4)^(2/3)`, `atanh(coth(c+d*x)^(1/3))*(b*coth(c+d*x)^4)^(2/3)/(d*coth(c+d*x)^(8/3))-1/4*(b*coth(c+d*x)^4)^(2/3)*log(1-coth(c+d*x)^(1/3)+coth(c+d*x)^(2/3))/(d*coth(c+d*x)^(8/3))+1/4*(b*coth(c+d*x)^4)^(2/3)*log(1+coth(c+d*x)^(1/3)+coth(c+d*x)^(2/3))/(d*coth(c+d*x)^(8/3))+1/2*arctan((1-2*coth(c+d*x)^(1/3))/sqrt(3))*(b*coth(c+d*x)^4)^(2/3)*sqrt(3)/(d*coth(c+d*x)^(8/3))-1/2*arctan((1+2*coth(c+d*x)^(1/3))/sqrt(3))*(b*coth(c+d*x)^4)^(2/3)*sqrt(3)/(d*coth(c+d*x)^(8/3))-3/5*(b*coth(c+d*x)^4)^(2/3)*tanh(c+d*x)/d`, []string{"b", "c", "d"}, "HyperbolicFunctions64HyperbolicCotangent64Parametric"},
	{`1/(b*coth(c+d*x)^4)^(2/3)`, `-3/5*coth(c+d*x)/(d*(b*coth(c+d*x)^4)^(2/3))+atanh(coth(c+d*x)^(1/3))*coth(c+d*x)^(8/3)/(d*(b*coth(c+d*x)^4)^(2/3))-1/4*coth(c+d*x)^(8/3)*log(1-coth(c+d*x)^(1/3)+coth(c+d*x)^(2/3))/(d*(b*coth(c+d*x)^4)^(2/3))+1/4*coth(c+d*x)^(8/3)*log(1+coth(c+d*x)^(1/3)+coth(c+d*x)^(2/3))/(d*(b*coth(c+d*x)^4)^(2/3))-1/2*arctan((1-2*coth(c+d*x)^(1/3))/sqrt(3))*coth(c+d*x)^(8/3)*sqrt(3)/(d*(b*coth(c+d*x)^4)^(2/3))+1/2*arctan((1+2*coth(c+d*x)^(1/3))/sqrt(3))*coth(c+d*x)^(8/3)*sqrt(3)/(d*(b*coth(c+d*x)^4)^(2/3))`, []string{"b", "c", "d"}, "HyperbolicFunctions64HyperbolicCotangent64Parametric"},
	{`(a*tanh(x)^3)^(3/2)`, `-2/3*a*sqrt(a*tanh(x)^3)-a*arctan(sqrt(tanh(x)))*sqrt(a*tanh(x)^3)/tanh(x)^(3/2)+a*atanh(sqrt(tanh(x)))*sqrt(a*tanh(x)^3)/tanh(x)^(3/2)-2/7*a*sqrt(a*tanh(x)^3)*tanh(x)^2`, []string{"a"}, "HyperbolicFunctions63HyperbolicTangent63Parametric"},
	{`tanh(8*x)^(1/3)`, `-1/16*log(1-tanh(8*x)^(2/3))+1/32*log(1+tanh(8*x)^(2/3)+tanh(8*x)^(4/3))-1/16*arctan((1+2*tanh(8*x)^(2/3))/sqrt(3))*sqrt(3)`, []string{}, "HyperbolicFunctions63HyperbolicTangent63Numeric"},
	{`sqrt(tanh(x)^3)`, `-2*coth(x)*sqrt(tanh(x)^3)+arctan(sqrt(tanh(x)))*sqrt(tanh(x)^3)/tanh(x)^(3/2)+atanh(sqrt(tanh(x)))*sqrt(tanh(x)^3)/tanh(x)^(3/2)`, []string{}, "HyperbolicFunctions63HyperbolicTangent63Numeric"},
	{`cosh(x)^(2/3)/sinh(x)^(8/3)`, `-3/5*cosh(x)^(5/3)/sinh(x)^(5/3)`, []string{}, "Miscellaneous67Numeric"},
	{`sinh(x)^(2/3)/cosh(x)^(8/3)`, `3/5*sinh(x)^(5/3)/cosh(x)^(5/3)`, []string{}, "Miscellaneous67Numeric"},
	{`sqrt(a+b*tanh(x)^2)*tanh(x)^2`, `-1/2*(a+2*b)*atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/sqrt(b)+atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))*sqrt(a+b)-1/2*sqrt(a+b*tanh(x)^2)*tanh(x)`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`sqrt(a+b*tanh(x)^2)*tanh(x)^4`, `1/8*(a^2-4*a*b-8*b^2)*atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/b^(3/2)+atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))*sqrt(a+b)-1/8*(a+4*b)*sqrt(a+b*tanh(x)^2)*tanh(x)/b-1/4*sqrt(a+b*tanh(x)^2)*tanh(x)^3`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^2*(a+b*tanh(x)^2)^(3/2)`, `(a+b)^(3/2)*atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))-1/8*(3*a^2+12*a*b+8*b^2)*atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/sqrt(b)-1/8*(5*a+4*b)*sqrt(a+b*tanh(x)^2)*tanh(x)-1/4*b*sqrt(a+b*tanh(x)^2)*tanh(x)^3`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`(a+b*tanh(x)^2)^(3/2)`, `(a+b)^(3/2)*atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))-1/2*(3*a+2*b)*atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))*sqrt(b)-1/2*b*sqrt(a+b*tanh(x)^2)*tanh(x)`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^4/sqrt(a+b*tanh(x)^2)`, `1/2*(a-2*b)*atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/b^(3/2)+atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/sqrt(a+b)-1/2*sqrt(a+b*tanh(x)^2)*tanh(x)/b`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^2/sqrt(a+b*tanh(x)^2)`, `-atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/sqrt(b)+atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/sqrt(a+b)`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`coth(x)^2*(a+b*tanh(x)^2)^(3/2)`, `-b^(3/2)*atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))+(a+b)^(3/2)*atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))-a*coth(x)*sqrt(a+b*tanh(x)^2)`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^4/(a+b*tanh(x)^2)^(3/2)`, `-atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/b^(3/2)+atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(3/2)+a*tanh(x)/(b*(a+b)*sqrt(a+b*tanh(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^2/(a+b*tanh(x)^2)^(3/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(3/2)-tanh(x)/((a+b)*sqrt(a+b*tanh(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`1/(a+b*tanh(x)^2)^(3/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(3/2)+b*tanh(x)/(a*(a+b)*sqrt(a+b*tanh(x)^2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`coth(x)^2/(a+b*tanh(x)^2)^(3/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(3/2)+b*coth(x)/(a*(a+b)*sqrt(a+b*tanh(x)^2))-(a+2*b)*coth(x)*sqrt(a+b*tanh(x)^2)/(a^2*(a+b))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^6/(a+b*tanh(x)^2)^(5/2)`, `-atanh(sqrt(b)*tanh(x)/sqrt(a+b*tanh(x)^2))/b^(5/2)+atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(5/2)+a*(a+2*b)*tanh(x)/(b^2*(a+b)^2*sqrt(a+b*tanh(x)^2))+1/3*a*tanh(x)^3/(b*(a+b)*(a+b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^4/(a+b*tanh(x)^2)^(5/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(5/2)-1/3*(a+4*b)*tanh(x)/(b*(a+b)^2*sqrt(a+b*tanh(x)^2))+1/3*a*tanh(x)/(b*(a+b)*(a+b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`tanh(x)^2/(a+b*tanh(x)^2)^(5/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(5/2)-1/3*(2*a-b)*tanh(x)/(a*(a+b)^2*sqrt(a+b*tanh(x)^2))-1/3*tanh(x)/((a+b)*(a+b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`1/(a+b*tanh(x)^2)^(5/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(5/2)+1/3*b*(5*a+2*b)*tanh(x)/(a^2*(a+b)^2*sqrt(a+b*tanh(x)^2))+1/3*b*tanh(x)/(a*(a+b)*(a+b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
	{`coth(x)^2/(a+b*tanh(x)^2)^(5/2)`, `atanh(sqrt(a+b)*tanh(x)/sqrt(a+b*tanh(x)^2))/(a+b)^(5/2)+1/3*b*(7*a+4*b)*coth(x)/(a^2*(a+b)^2*sqrt(a+b*tanh(x)^2))-1/3*(3*a+2*b)*(a+4*b)*coth(x)*sqrt(a+b*tanh(x)^2)/(a^3*(a+b)^2)+1/3*b*coth(x)/(a*(a+b)*(a+b*tanh(x)^2)^(3/2))`, []string{"a", "b"}, "HyperbolicFunctions63HyperbolicTangent632Parametric"},
}

// hyperbolicTangentChartEquivalenceSkips names the rows whose answer is an antiderivative (the route
// returns it and the both-sign complex sweep of verifyRenderedAnswerNumeric is a Match) but for which
// the RubiResultEquivalent comparison is a false negative; the equivalence step is skipped with the
// reason. tanh(8*x)^(1/3): rubiTrigCarrierEquivalent decides a parameter-free row by the REAL-sample
// derivative check verifyAntiderivativeNumericVerdict, whose sample positions are seeded by the string
// lengths (so a spelling change moves them). For the printed answer the converged disagreement is at
// x0 = 1.928343, where tanh(8*x0) = 1 - 4e-14: the answer is constant to float64 resolution there (its
// central difference is exactly 0, the integrand is 1), a saturation artifact of the sampler and not
// a spelling effect (the cbrt rewrite of RUBI's own answer fails the same check, RUBI's own spelling
// passes it). At moderate x the answer's central difference agrees with the integrand to 4e-11
// (x = 0.3), and the answer equals RUBI's up to an additive constant (log(c-1) = log(1-c) + i*pi on
// 0 < tanh < 1, and atan((2c+1)/sqrt(3)) - atan((2c-1)/sqrt(3)) = pi/2 - atan((1+2c^2)/sqrt(3))).
var hyperbolicTangentChartEquivalenceSkips = map[string]string{
	"tanh(8*x)^(1/3)": "RubiResultEquivalent real-sample derivative check saturates in float64 at x0 = 1.928 (false FAIL); the complex sweep is a Match",
}

// hyperbolicTangentChartVariations are integrands outside the RUBI list that the same charts handle:
// numeric slope and offset, products, mixed tanh/coth/sech/csch spellings, trinomial radicands.
var hyperbolicTangentChartVariations = []string{
	"sech(x)^4*(a+b*tanh(x)^2)^p",
	"coth(x)^3*sqrt(a+b*coth(x)^2+c*coth(x)^4)",
	"sqrt(3+5*tanh(2*x+1)^2)*tanh(2*x+1)^2",
	"csch(x)^2*sqrt(a+b*coth(x)^2)",
	"sech(c+d*x)^2/(a+b*tanh(c+d*x)^2)^(3/2)",
	"(a+b*sech(x)^2)^(5/2)*sinh(x)^2",
	"sqrt(a+b*tanh(x)+c*tanh(x)^2)*sech(x)^2",
	"(a+b*coth(x)^4)^(1/3)*coth(x)^2",
	"cbrt(a+b*tanh(x)^2)*sinh(x)^2/cosh(x)^2",
	"(d*tanh(x))^p*sinh(x)^2",
	"1/(a+b*csch(x)^2)^(3/2)",
	"tanh(x)^2/sqrt(a+b*sech(x)^2)",
}

// hyperbolicTangentChartImageAt builds the tanh-chart (coth=false) or coth-chart (coth=true) image of
// the integrand exactly as the route's candidate builder does and returns it together with the locally
// constant extra factors, the chart variable, theta and the slope beta.
func hyperbolicTangentChartImageAt(t *testing.T, integrand ast.Expr, coth bool) (image ast.Expr, extras []ast.Expr, uVar string, theta, beta ast.Expr, built bool) {
	t.Helper()
	if !containsHyperbolicCall(integrand) {
		t.Fatalf("%s: no hyperbolic call", formatExpr(integrand))
	}
	working, theta, thetaStr, beta, ok := oddParityPrepareHyperbolic(integrand, "x")
	if !ok {
		return nil, nil, "", nil, nil, false
	}
	uVar = freshVariableName("u", integrand)
	image, extras, _, ok = oddParityTangentImagesWithKappa(working, theta, thetaStr, beta, uVar, "x", coth, true)
	if !ok {
		return nil, nil, "", nil, nil, false
	}
	return image, extras, uVar, theta, beta, true
}

// hyperbolicTangentChartResidual checks, independently of any integrator, the identity the chart
// rests on: at complex points (principal branches everywhere) the integrand satisfies
// F(x) = (prod extras)(x) * h(u) * beta * J(u) with u = tanh(theta(x)) (coth(theta(x)) for the coth
// chart) and J = 1-u^2 for BOTH charts. jacobian overrides J (negative controls). tamper alters the
// image. It returns the largest relative residual and the number of samples compared.
func hyperbolicTangentChartResidual(t *testing.T, integrand string, coth bool, tamper func(ast.Expr) ast.Expr, jacobian func(u complex128) complex128) (worst float64, compared int, built bool) {
	t.Helper()
	parsed, errs := parser.Parse(integrand)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("integrand %q did not parse: %v", integrand, errs)
	}
	image, extras, uVar, theta, beta, ok := hyperbolicTangentChartImageAt(t, parsed, coth)
	if !ok {
		return 0, 0, false
	}
	if tamper != nil {
		image = tamper(image)
	}
	if jacobian == nil {
		jacobian = func(u complex128) complex128 { return 1 - u*u }
	}
	params := collectFreeParams(parsed, "x")
	paramSets := []map[string]complex128{{}, {}, {}}
	values := []complex128{1.3, -0.8, 2.1 + 0.4i, 0.55, -1.7, 0.9 - 0.3i, 3.2, 0.65 + 0.2i}
	for si := range paramSets {
		for pi, name := range params {
			paramSets[si][name] = values[(pi*3+si*2)%len(values)]
		}
	}
	points := []complex128{0.37 + 0.21i, -0.8 + 0.33i, 1.9 - 0.27i, 0.15 + 0.6i, -1.3 - 0.45i}
	for _, ps := range paramSets {
		for _, x0 := range points {
			env := map[string]complex128{"x": x0}
			for k, v := range ps {
				env[k] = v
			}
			th, err := cdEval(theta, "x", env)
			if err != nil {
				t.Fatalf("theta did not evaluate: %v", err)
			}
			// Keep |Re theta| moderate: 1 - tanh(theta)^2 cancels catastrophically for a large real part
			// (tanh(8*x) at x = 1.9), which would show as noise, not as a failure of the identity.
			if r := math.Abs(real(th.v)); r > 2 {
				env["x"] = x0 * complex(2/r, 0)
				if th, err = cdEval(theta, "x", env); err != nil {
					t.Fatalf("theta did not evaluate: %v", err)
				}
			}
			f, err := cdEval(parsed, "x", env)
			if err != nil {
				continue // outside the domain of the integrand at this sample
			}
			bv, err := cdEval(beta, "x", env)
			if err != nil {
				t.Fatalf("beta did not evaluate: %v", err)
			}
			factor := complex(1, 0)
			for _, extra := range extras {
				ev, eerr := cdEval(extra, "x", env)
				if eerr != nil {
					factor = cmplx.NaN()
					break
				}
				factor *= ev.v
			}
			if cmplx.IsNaN(factor) {
				continue
			}
			u := cmplx.Tanh(th.v)
			if coth {
				u = 1 / u
			}
			imgEnv := map[string]complex128{uVar: u}
			for k, v := range ps {
				imgEnv[k] = v
			}
			h, err := cdEval(image, "\x00none", imgEnv)
			if err != nil {
				t.Fatalf("image of %q did not evaluate at %v: %v", integrand, x0, err)
			}
			want := factor * h.v * bv.v * jacobian(u)
			if r := cmplx.Abs(f.v-want) / (1 + cmplx.Abs(f.v)); r > worst {
				worst = r
			}
			compared++
		}
	}
	return worst, compared, true
}

// TestHyperbolicTangentChartImageIsValueIdentity: for every RUBI row and variation, whichever of the
// two charts builds an image satisfies F = (extras) h(u) beta (1-u^2) as an identity of values at
// complex sample points, with parameters of both signs.
func TestHyperbolicTangentChartImageIsValueIdentity(t *testing.T) {
	integrands := map[string]bool{}
	var ordered []string
	for _, row := range hyperbolicTangentChartRows {
		if !integrands[row.integrand] {
			integrands[row.integrand] = true
			ordered = append(ordered, row.integrand)
		}
	}
	ordered = append(ordered, hyperbolicTangentChartVariations...)
	builtCount := 0
	builtByChart := map[bool]int{}
	for _, integrand := range ordered {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			builtAny := false
			for _, coth := range []bool{false, true} {
				worst, compared, built := hyperbolicTangentChartResidual(t, integrand, coth, nil, nil)
				if !built {
					continue
				}
				builtAny = true
				builtByChart[coth]++
				if compared < 6 {
					t.Fatalf("%q coth=%v: only %d samples compared", integrand, coth, compared)
				}
				if worst > 1e-8 {
					t.Fatalf("%q coth=%v: F differs from extras * h(u) beta (1-u^2) by %g over %d samples", integrand, coth, worst, compared)
				}
			}
			if builtAny {
				builtCount++
				return
			}
			// A row may have no tangent image at all (a radicand with a (1-u^2) denominator that is not
			// polynomial in u, an odd total degree handled by an odd chart): then the plan must not
			// offer a tangent candidate either, which TestHyperbolicTangentChartDeclines checks.
			t.Logf("%q: neither chart builds an image (declined)", integrand)
		})
	}
	if builtCount < len(ordered)/2 {
		t.Fatalf("only %d of %d integrands built a tangent image", builtCount, len(ordered))
	}
	// Both charts must be exercised: the coth chart has S = u^2-1 but the same Jacobian 1-u^2.
	if builtByChart[false] < 10 || builtByChart[true] < 10 {
		t.Fatalf("images built: tanh chart %d, coth chart %d, want at least 10 of each", builtByChart[false], builtByChart[true])
	}
	t.Logf("images built: tanh chart %d, coth chart %d of %d integrands", builtByChart[false], builtByChart[true], len(ordered))
}

// Negative controls: the identity check must see a tampered image. A copy scaled by 11/10 and a copy
// with the CIRCULAR Jacobian 1+u^2 in place of 1-u^2 are both refuted on every built image.
func TestHyperbolicTangentChartIdentityNegativeControl(t *testing.T) {
	scaled := func(e ast.Expr) ast.Expr { return ast.NewMul(ast.NewNumberLiteral(big.NewRat(11, 10)), e) }
	circularJacobian := func(u complex128) complex128 { return 1 + u*u }
	checked := 0
	for _, row := range hyperbolicTangentChartRows {
		for _, coth := range []bool{false, true} {
			worst, compared, built := hyperbolicTangentChartResidual(t, row.integrand, coth, scaled, nil)
			if !built {
				continue
			}
			checked++
			if compared == 0 || worst < 1e-3 {
				t.Errorf("%q coth=%v: the 11/10 copy passed the identity check (residual %g over %d samples)", row.integrand, coth, worst, compared)
			}
			worst, compared, _ = hyperbolicTangentChartResidual(t, row.integrand, coth, nil, circularJacobian)
			if compared == 0 || worst < 1e-3 {
				t.Errorf("%q coth=%v: the circular Jacobian passed the identity check (residual %g over %d samples)", row.integrand, coth, worst, compared)
			}
		}
	}
	if checked == 0 {
		t.Fatal("no image was built")
	}
}

// TestHyperbolicTangentChartRubiRows integrates every RUBI row of the list through the public string
// API: the answer must be an elementary or special-function antiderivative (not the undecided text or
// a non-elementary verdict) and must be equivalent to RUBI's own answer under RubiResultEquivalent.
func TestHyperbolicTangentChartRubiRows(t *testing.T) {
	for i, row := range hyperbolicTangentChartRows {
		row := row
		// The index prefix lets a single row be run alone (-run 'TestHyperbolicTangentChartRubiRows/^r07_'):
		// integrands contain "/", which a -run pattern would split at.
		name := fmt.Sprintf("r%02d_%s_%s", i, strings.TrimPrefix(row.test, "HyperbolicFunctions"), row.integrand)
		t.Run(name, func(t *testing.T) {
			start := time.Now()
			got, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			elapsed := time.Since(start)
			t.Logf("%v answer=%s", elapsed.Round(time.Millisecond), got)
			if err != nil {
				t.Fatalf("IntegrateStringWithParams(%q): %v", row.integrand, err)
			}
			if IsNoElementaryAnswerOutput(got) || strings.TrimSpace(got) == "" {
				t.Fatalf("%q printed %q after %v, want an antiderivative", row.integrand, got, elapsed)
			}
			reason, skipEquivalence := hyperbolicTangentChartEquivalenceSkips[row.integrand]
			if !skipEquivalence && !RubiResultEquivalent(row.integrand, "x", got, row.expected) {
				t.Fatalf("%q: answer is not equivalent to RUBI's\nanswer: %s\nrubi:   %s", row.integrand, got, row.expected)
			}
			// An independent veto: the both-sign complex numeric sweep must not REFUTE the printed answer
			// against the integrand (an inconclusive verdict, e.g. for AppellF1, is not a failure).
			if v := verifyRenderedAnswerNumeric(row.integrand, got, "x"); v == renderedMismatch {
				t.Fatalf("%q: the printed answer is refuted by the numeric sweep\nanswer: %s", row.integrand, got)
			} else {
				t.Logf("numeric verdict %v", v)
				if skipEquivalence && v != renderedMatch {
					t.Fatalf("%q: skipped row must be a rendered Match, got %v\nanswer: %s", row.integrand, v, got)
				}
			}
			if skipEquivalence {
				t.Skip(reason)
			}
		})
	}
}

// TestHyperbolicTangentChartPrincipalCubeRoot: the route keeps the PRINCIPAL spelling of a cube root.
// The inner pipeline prints the generator of y^3 = u as cbrt(u), the REAL cube root of a negative
// real, while the image of tanh(8*x)^(1/3) carries the principal power u^(1/3); the two differ by a
// cube root of unity wherever u < 0, so an answer spelled with cbrt(tanh(8*x)) is the antiderivative
// of the real-root integrand, not of the principal one, on the half-line tanh(8*x) < 0. The route
// substitutes the image's own spelling back (hyperbolicPrincipalCubeRootText); the answer it returns
// must contain no cbrt call and must differentiate to the integrand at real NEGATIVE x (where the
// principal power is non-real) as well as at complex points. (The public string API later re-spells
// every third power as cbrt in its display layer, rewriteThirdPowersToCbrt, so the test calls the
// route.)
func TestHyperbolicTangentChartPrincipalCubeRoot(t *testing.T) {
	for _, integrand := range []string{
		"tanh(8*x)^(1/3)",
		"tanh(x)^(2/3)",
		"(1-tanh(2*x)^2)^(1/3)*tanh(2*x)^2",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed := mustParseForTangentTest(t, integrand)
			var proof bool
			answer, ok := tryIntegrateHyperbolicOddParityChain(parsed, "x", &proof, nil)
			if !ok {
				t.Skipf("the route declines %q (nothing to check)", integrand)
			}
			if strings.Contains(strings.ToLower(answer), "cbrt(") {
				t.Fatalf("route answer for %q is spelled with cbrt, the real cube root: %s", integrand, answer)
			}
			ans := mustParseForTangentTest(t, answer)
			checked := 0
			for _, x0 := range []complex128{-0.3, -0.12, -0.45, 0.2, 0.33, complex(-0.3, 0.2), complex(0.25, -0.15), complex(-0.2, -0.1)} {
				env := map[string]complex128{"x": x0}
				f, err := cdEval(parsed, "x", env)
				if err != nil {
					continue
				}
				a, err := cdEval(ans, "x", env)
				if err != nil {
					continue
				}
				if r := cmplx.Abs(a.d-f.v) / (1 + cmplx.Abs(f.v)); r > 1e-8 {
					t.Fatalf("%q at x=%v: answer' = %v but integrand = %v (relative error %g)\nanswer: %s", integrand, x0, a.d, f.v, r, answer)
				}
				checked++
			}
			if checked < 6 {
				t.Fatalf("%q: only %d sample points evaluated", integrand, checked)
			}
		})
	}
	// The textual rewrite itself: balanced parentheses, nesting, token boundaries.
	for _, tc := range [][2]string{
		{"cbrt(u)", "((u)^(1/3))"},
		{"cbrt(u)^2 - 3*cbrt(a+b*u)", "((u)^(1/3))^2 - 3*((a+b*u)^(1/3))"},
		{"log(cbrt(x*cbrt(y)) - 1)", "log(((x*((y)^(1/3)))^(1/3)) - 1)"},
		{"xcbrt(z) + sqrt(u)", "xcbrt(z) + sqrt(u)"},
		{"no roots here", "no roots here"},
	} {
		if got := hyperbolicPrincipalCubeRootText(tc[0]); got != tc[1] {
			t.Errorf("hyperbolicPrincipalCubeRootText(%q) = %q, want %q", tc[0], got, tc[1])
		}
	}
}

// TestHyperbolicTangentChartDeclines: the hyperbolic plan offers no tangent candidate when the chart
// does not apply.
//   - sinh(x)*sqrt(a+b*tanh(x)^2): ODD total degree in sinh, cosh; an odd chart handles it.
//   - sin(x)^2*sqrt(a+b*tanh(x)^2): a circular function at the variable next to a hyperbolic one.
//   - tanh(x^2)^(1/3), tanh(a+b*log(x))^p: the slope of the argument is not free of x.
func TestHyperbolicTangentChartDeclines(t *testing.T) {
	for _, integrand := range []string{
		"sinh(x)*sqrt(a+b*tanh(x)^2)",
		"sin(x)^2*sqrt(a+b*tanh(x)^2)",
		"tanh(x^2)^(1/3)",
		"tanh(a+b*log(x))^p",
	} {
		integrand := integrand
		t.Run(integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", integrand, errs)
			}
			// Candidates of the builder itself (when the argument is readable at all).
			if working, theta, thetaStr, beta, ok := oddParityPrepareHyperbolic(parsed, "x"); ok {
				uVar := freshVariableName("u", parsed)
				if cands := oddParityHyperbolicTangentCandidates(parsed, working, thetaStr, beta, uVar, "x"); len(cands) > 0 {
					t.Fatalf("%q: the builder offered %d tangent candidate(s) for theta=%s", integrand, len(cands), formatExpr(theta))
				}
			}
			// And the plan.
			if _, _, cands, ok := oddParityPlanHyperbolic(parsed, "x"); ok {
				for _, c := range cands {
					if c.chart.tangent {
						t.Fatalf("%q: the hyperbolic plan offered the tangent chart %s", integrand, c.chart.kept)
					}
				}
			}
		})
	}
}

// TestHyperbolicTangentChartPlanOffersTangent: when no older chart applies (even total degree) the
// plan offers the tangent charts, the coth chart first for a coth inside a radical.
func TestHyperbolicTangentChartPlanOffersTangent(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		first     string
	}{
		{"sqrt(a+b*tanh(x)^2)*tanh(x)^2", "tanh"},
		{"1/(a+b*tanh(x)^2)^(3/2)", "tanh"},
		{"coth(x)^2*sqrt(a+b*coth(x)^2)", "coth"},
		{"tanh(x)^2/(a+b*coth(x)^2)^(3/2)", "coth"},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			parsed, errs := parser.Parse(tc.integrand)
			if len(errs) > 0 || parsed == nil {
				t.Fatalf("integrand %q did not parse: %v", tc.integrand, errs)
			}
			_, _, cands, ok := oddParityPlanHyperbolic(parsed, "x")
			if !ok || len(cands) == 0 {
				t.Fatalf("plan declined %q", tc.integrand)
			}
			if !cands[0].chart.tangent || !cands[0].chart.hyperbolic || cands[0].chart.kept != tc.first {
				t.Fatalf("first candidate of %q is %+v, want the %s tangent chart", tc.integrand, cands[0].chart, tc.first)
			}
		})
	}
	if !oddParityPrefersCoth(mustParseForTangentTest(t, "sqrt(d*coth(x))"), "x") || oddParityPrefersCoth(mustParseForTangentTest(t, "sqrt(d*tanh(x))*coth(x)"), "x") {
		t.Fatal("oddParityPrefersCoth: coth in a radical must order the coth chart first, tanh in a radical must not")
	}
}

func mustParseForTangentTest(t *testing.T, text string) ast.Expr {
	t.Helper()
	parsed, errs := parser.Parse(text)
	if len(errs) > 0 || parsed == nil {
		t.Fatalf("%q did not parse: %v", text, errs)
	}
	return parsed
}
