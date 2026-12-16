package polynomial

import (
	"math"
	"math/cmplx"
	"strings"
	"testing"
)

// Ferratica-at9jm.1: x^M times Ei, Si, Ci, Shi, Chi, Gamma(p, .), FresnelS or FresnelC of
// d*(a+b*log(c*x^n)) by the logarithmic chart and by parts (integrate_log_argument_special.go), and
// (d*x)^m*GAMMA(k,b*x), (c+d*x)^m*GAMMA(k,a+b*x) for a positive integer k in t = c + d*x
// (integrate_gamma_affine_power_base.go).

// at9jm1Rows are the batch-18 rows of the family: suite, line, integrand, parameters and RUBI's answer.
var at9jm1Rows = []struct {
	suite     string
	line      int
	integrand string
	params    []string
	expected  string
}{
	{"8.82", 53, `x^2*FresnelS(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `(1/12-1/12*i)*e^(9/2*i/(pi*b^2*d^2*n^2)-3*a/(b*n))*x^3*erf((1/2+1/2*i)*(i*pi*a*b*d^2+3/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(c*x^n)^(3/n)+(1/12-1/12*i)*e^((-9/2*i)/(pi*b^2*d^2*n^2)-3*a/(b*n))*x^3*erfi((1/2+1/2*i)*(-i*pi*a*b*d^2+3/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(c*x^n)^(3/n)+1/3*x^3*FresnelS(d*(a+b*log(c*x^n)))`},
	{"8.82", 54, `x*FresnelS(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `(1/8-1/8*i)*e^((2*i-2*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*x^2*erf((1/2+1/2*i)*(i*pi*a*b*d^2+2/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(c*x^n)^(2/n)+(1/8-1/8*i)*x^2*erfi((1/2+1/2*i)*(-i*pi*a*b*d^2+2/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(2*(i+pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*(c*x^n)^(2/n))+1/2*x^2*FresnelS(d*(a+b*log(c*x^n)))`},
	{"8.82", 55, `FresnelS(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `(1/4-1/4*i)*x*erf((1/2+1/2*i)*(i*pi*a*b*d^2+1/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(1/2*((-i)/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n))+(1/4-1/4*i)*x*erfi((1/2+1/2*i)*(-i*pi*a*b*d^2+1/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(1/2*(i/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n))+x*FresnelS(d*(a+b*log(c*x^n)))`},
	{"8.82", 56, `FresnelS(d*(a+b*log(c*x^n)))/x`, []string{"a", "b", "c", "d", "n"}, `cos(1/2*pi*d^2*(a+b*log(c*x^n))^2)/(pi*b*d*n)+FresnelS(d*(a+b*log(c*x^n)))*(a+b*log(c*x^n))/(b*n)`},
	{"8.82", 57, `FresnelS(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `(1/4-1/4*i)*e^(1/2*(i/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n)*erf((1/2+1/2*i)*(-i*pi*a*b*d^2+1/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/x+(1/4-1/4*i)*e^(1/2*((-i)/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n)*erfi((1/2+1/2*i)*(i*pi*a*b*d^2+1/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/x-FresnelS(d*(a+b*log(c*x^n)))/x`},
	{"8.82", 58, `FresnelS(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `(1/8-1/8*i)*e^((2*i+2*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*(c*x^n)^(2/n)*erf((1/2+1/2*i)*(-i*pi*a*b*d^2+2/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/x^2+(1/8-1/8*i)*(c*x^n)^(2/n)*erfi((1/2+1/2*i)*(i*pi*a*b*d^2+2/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(2*(i-pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*x^2)-1/2*FresnelS(d*(a+b*log(c*x^n)))/x^2`},
	{"8.82", 59, `(e*x)^m*FresnelS(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `(1/4-1/4*i)*e^(1/2*i*(1+m)*(1+m+2*i*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*x*(e*x)^m*erf((1/2+1/2*i)*(1+m+i*pi*a*b*d^2*n+i*pi*b^2*d^2*n*log(c*x^n))/(b*d*n*sqrt(pi)))/((1+m)*(c*x^n)^((1+m)/n))+(1/4-1/4*i)*x*(e*x)^m*erfi((1/2+1/2*i)*(1+m-i*pi*a*b*d^2*n-i*pi*b^2*d^2*n*log(c*x^n))/(b*d*n*sqrt(pi)))/(e^(1/2*i*(1+m)*(1+m-2*i*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*(1+m)*(c*x^n)^((1+m)/n))+(e*x)^(1+m)*FresnelS(d*(a+b*log(c*x^n)))/(e*(1+m))`},
	{"8.82", 162, `x^2*FresnelC(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `(1/12+1/12*i)*e^(9/2*i/(pi*b^2*d^2*n^2)-3*a/(b*n))*x^3*erf((1/2+1/2*i)*(i*pi*a*b*d^2+3/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(c*x^n)^(3/n)+(-1/12-1/12*i)*e^((-9/2*i)/(pi*b^2*d^2*n^2)-3*a/(b*n))*x^3*erfi((1/2+1/2*i)*(-i*pi*a*b*d^2+3/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(c*x^n)^(3/n)+1/3*x^3*FresnelC(d*(a+b*log(c*x^n)))`},
	{"8.82", 163, `x*FresnelC(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `(1/8+1/8*i)*e^((2*i-2*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*x^2*erf((1/2+1/2*i)*(i*pi*a*b*d^2+2/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(c*x^n)^(2/n)+(-1/8-1/8*i)*x^2*erfi((1/2+1/2*i)*(-i*pi*a*b*d^2+2/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(2*(i+pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*(c*x^n)^(2/n))+1/2*x^2*FresnelC(d*(a+b*log(c*x^n)))`},
	{"8.82", 164, `FresnelC(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `(1/4+1/4*i)*x*erf((1/2+1/2*i)*(i*pi*a*b*d^2+1/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(1/2*((-i)/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n))+(-1/4-1/4*i)*x*erfi((1/2+1/2*i)*(-i*pi*a*b*d^2+1/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(1/2*(i/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n))+x*FresnelC(d*(a+b*log(c*x^n)))`},
	{"8.82", 165, `FresnelC(d*(a+b*log(c*x^n)))/x`, []string{"a", "b", "c", "d", "n"}, `FresnelC(d*(a+b*log(c*x^n)))*(a+b*log(c*x^n))/(b*n)-sin(1/2*pi*d^2*(a+b*log(c*x^n))^2)/(pi*b*d*n)`},
	{"8.82", 166, `FresnelC(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `(1/4+1/4*i)*e^(1/2*(i/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n)*erf((1/2+1/2*i)*(-i*pi*a*b*d^2+1/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/x+(-1/4-1/4*i)*e^(1/2*((-i)/(pi*d^2)+2*a*b*n)/(b^2*n^2))*(c*x^n)^(1/n)*erfi((1/2+1/2*i)*(i*pi*a*b*d^2+1/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/x-FresnelC(d*(a+b*log(c*x^n)))/x`},
	{"8.82", 167, `FresnelC(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `(1/8+1/8*i)*e^((2*i+2*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*(c*x^n)^(2/n)*erf((1/2+1/2*i)*(-i*pi*a*b*d^2+2/n-i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/x^2+(-1/8-1/8*i)*(c*x^n)^(2/n)*erfi((1/2+1/2*i)*(i*pi*a*b*d^2+2/n+i*pi*b^2*d^2*log(c*x^n))/(b*d*sqrt(pi)))/(e^(2*(i-pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*x^2)-1/2*FresnelC(d*(a+b*log(c*x^n)))/x^2`},
	{"8.82", 168, `(e*x)^m*FresnelC(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `(1/4+1/4*i)*e^(1/2*i*(1+m)*(1+m+2*i*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*x*(e*x)^m*erf((1/2+1/2*i)*(1+m+i*pi*a*b*d^2*n+i*pi*b^2*d^2*n*log(c*x^n))/(b*d*n*sqrt(pi)))/((1+m)*(c*x^n)^((1+m)/n))+(-1/4-1/4*i)*x*(e*x)^m*erfi((1/2+1/2*i)*(1+m-i*pi*a*b*d^2*n-i*pi*b^2*d^2*n*log(c*x^n))/(b*d*n*sqrt(pi)))/(e^(1/2*i*(1+m)*(1+m-2*i*pi*a*b*d^2*n)/(pi*b^2*d^2*n^2))*(1+m)*(c*x^n)^((1+m)/n))+(e*x)^(1+m)*FresnelC(d*(a+b*log(c*x^n)))/(e*(1+m))`},
	{"8.83", 174, `x^2*Ei(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/3*x^3*Ei(d*(a+b*log(c*x^n)))-1/3*x^3*Ei((3+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))`},
	{"8.83", 175, `x*Ei(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/2*x^2*Ei(d*(a+b*log(c*x^n)))-1/2*x^2*Ei((2+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))`},
	{"8.83", 176, `Ei(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `x*Ei(d*(a+b*log(c*x^n)))-x*Ei((1+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))`},
	{"8.83", 178, `Ei(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `-Ei(d*(a+b*log(c*x^n)))/x+e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1-b*d*n)*(a+b*log(c*x^n))/(b*n))/x`},
	{"8.83", 179, `Ei(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `-1/2*Ei(d*(a+b*log(c*x^n)))/x^2+1/2*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2-b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2`},
	{"8.83", 180, `(e*x)^m*Ei(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `(e*x)^(1+m)*Ei(d*(a+b*log(c*x^n)))/(e*(1+m))-(e*x)^(1+m)*Ei((1+m+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*e*(1+m)*(c*x^n)^((1+m)/n))`},
	{"8.84", 31, `x^2*Si(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `-1/6*i*x^3*Ei((3-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))+1/6*i*x^3*Ei((3+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))+1/3*x^3*Si(d*(a+b*log(c*x^n)))`},
	{"8.84", 32, `x*Si(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `-1/4*i*x^2*Ei((2-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))+1/4*i*x^2*Ei((2+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))+1/2*x^2*Si(d*(a+b*log(c*x^n)))`},
	{"8.84", 33, `Si(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `-1/2*i*x*Ei((1-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))+1/2*i*x*Ei((1+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))+x*Si(d*(a+b*log(c*x^n)))`},
	{"8.84", 35, `Si(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `-1/2*i*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x+1/2*i*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x-Si(d*(a+b*log(c*x^n)))/x`},
	{"8.84", 36, `Si(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `-1/4*i*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2+1/4*i*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2-1/2*Si(d*(a+b*log(c*x^n)))/x^2`},
	{"8.84", 37, `(e*x)^m*Si(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `-1/2*i*x*(e*x)^m*Ei((1+m-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))+1/2*i*x*(e*x)^m*Ei((1+m+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))+(e*x)^(1+m)*Si(d*(a+b*log(c*x^n)))/(e*(1+m))`},
	{"8.84", 99, `x^2*Ci(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/3*x^3*Ci(d*(a+b*log(c*x^n)))-1/6*x^3*Ei((3-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))-1/6*x^3*Ei((3+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))`},
	{"8.84", 100, `x*Ci(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/2*x^2*Ci(d*(a+b*log(c*x^n)))-1/4*x^2*Ei((2-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))-1/4*x^2*Ei((2+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))`},
	{"8.84", 101, `Ci(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `x*Ci(d*(a+b*log(c*x^n)))-1/2*x*Ei((1-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))-1/2*x*Ei((1+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))`},
	{"8.84", 103, `Ci(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `-Ci(d*(a+b*log(c*x^n)))/x+1/2*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x+1/2*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x`},
	{"8.84", 104, `Ci(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `-1/2*Ci(d*(a+b*log(c*x^n)))/x^2+1/4*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2+1/4*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2`},
	{"8.84", 105, `(e*x)^m*Ci(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `(e*x)^(1+m)*Ci(d*(a+b*log(c*x^n)))/(e*(1+m))-1/2*x*(e*x)^m*Ei((1+m-i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))-1/2*x*(e*x)^m*Ei((1+m+i*b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))`},
	{"8.85", 31, `x^2*Shi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/6*x^3*Ei((3-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))-1/6*x^3*Ei((3+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))+1/3*x^3*Shi(d*(a+b*log(c*x^n)))`},
	{"8.85", 32, `x*Shi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/4*x^2*Ei((2-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))-1/4*x^2*Ei((2+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))+1/2*x^2*Shi(d*(a+b*log(c*x^n)))`},
	{"8.85", 33, `Shi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/2*x*Ei((1-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))-1/2*x*Ei((1+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))+x*Shi(d*(a+b*log(c*x^n)))`},
	{"8.85", 35, `Shi(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `1/2*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1-b*d*n)*(a+b*log(c*x^n))/(b*n))/x-1/2*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1+b*d*n)*(a+b*log(c*x^n))/(b*n))/x-Shi(d*(a+b*log(c*x^n)))/x`},
	{"8.85", 36, `Shi(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `1/4*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2-b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2-1/4*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2+b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2-1/2*Shi(d*(a+b*log(c*x^n)))/x^2`},
	{"8.85", 37, `(e*x)^m*Shi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `1/2*x*(e*x)^m*Ei((1+m-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))-1/2*x*(e*x)^m*Ei((1+m+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))+(e*x)^(1+m)*Shi(d*(a+b*log(c*x^n)))/(e*(1+m))`},
	{"8.85", 99, `x^2*Chi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/3*x^3*Chi(d*(a+b*log(c*x^n)))-1/6*x^3*Ei((3-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))-1/6*x^3*Ei((3+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(3*a/(b*n))*(c*x^n)^(3/n))`},
	{"8.85", 100, `x*Chi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `1/2*x^2*Chi(d*(a+b*log(c*x^n)))-1/4*x^2*Ei((2-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))-1/4*x^2*Ei((2+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(2*a/(b*n))*(c*x^n)^(2/n))`},
	{"8.85", 101, `Chi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n"}, `x*Chi(d*(a+b*log(c*x^n)))-1/2*x*Ei((1-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))-1/2*x*Ei((1+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a/(b*n))*(c*x^n)^(1/n))`},
	{"8.85", 103, `Chi(d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n"}, `-Chi(d*(a+b*log(c*x^n)))/x+1/2*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1-b*d*n)*(a+b*log(c*x^n))/(b*n))/x+1/2*e^(a/(b*n))*(c*x^n)^(1/n)*Ei(-(1+b*d*n)*(a+b*log(c*x^n))/(b*n))/x`},
	{"8.85", 104, `Chi(d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n"}, `-1/2*Chi(d*(a+b*log(c*x^n)))/x^2+1/4*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2-b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2+1/4*e^(2*a/(b*n))*(c*x^n)^(2/n)*Ei(-(2+b*d*n)*(a+b*log(c*x^n))/(b*n))/x^2`},
	{"8.85", 105, `(e*x)^m*Chi(d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n"}, `(e*x)^(1+m)*Chi(d*(a+b*log(c*x^n)))/(e*(1+m))-1/2*x*(e*x)^m*Ei((1+m-b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))-1/2*x*(e*x)^m*Ei((1+m+b*d*n)*(a+b*log(c*x^n))/(b*n))/(e^(a*(1+m)/(b*n))*(1+m)*(c*x^n)^((1+m)/n))`},
	{"8.86", 75, `(d*x)^m*GAMMA(3,b*x)`, []string{"b", "d", "m"}, `(d*x)^(1+m)*GAMMA(3,b*x)/(d*(1+m))-(d*x)^m*GAMMA(4+m,b*x)/(b*(1+m)*(b*x)^m)`},
	{"8.86", 76, `(d*x)^m*GAMMA(2,b*x)`, []string{"b", "d", "m"}, `(d*x)^(1+m)*GAMMA(2,b*x)/(d*(1+m))-(d*x)^m*GAMMA(3+m,b*x)/(b*(1+m)*(b*x)^m)`},
	{"8.86", 178, `(c+d*x)^m*GAMMA(3,a+b*x)`, []string{"a", "b", "c", "d", "m"}, `(c+d*x)^(1+m)*GAMMA(3,a+b*x)/(d*(1+m))-e^(-a+b*c/d)*(b*c-a*d)^2*(c+d*x)^m*GAMMA(2+m,b*(c+d*x)/d)/(b*d^2*(1+m)*(b*(c+d*x)/d)^m)+2*e^(-a+b*c/d)*(b*c-a*d)*(c+d*x)^m*GAMMA(3+m,b*(c+d*x)/d)/(b*d*(1+m)*(b*(c+d*x)/d)^m)-e^(-a+b*c/d)*(c+d*x)^m*GAMMA(4+m,b*(c+d*x)/d)/(b*(1+m)*(b*(c+d*x)/d)^m)`},
	{"8.86", 179, `(c+d*x)^m*GAMMA(2,a+b*x)`, []string{"a", "b", "c", "d", "m"}, `(c+d*x)^(1+m)*GAMMA(2,a+b*x)/(d*(1+m))+e^(-a+b*c/d)*(b*c-a*d)*(c+d*x)^m*GAMMA(2+m,b*(c+d*x)/d)/(b*d*(1+m)*(b*(c+d*x)/d)^m)-e^(-a+b*c/d)*(c+d*x)^m*GAMMA(3+m,b*(c+d*x)/d)/(b*(1+m)*(b*(c+d*x)/d)^m)`},
	{"8.86", 195, `x^2*GAMMA(p,d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n", "p"}, `1/3*x^3*GAMMA(p,d*(a+b*log(c*x^n)))-1/3*x^3*GAMMA(p,-(3-b*d*n)*(a+b*log(c*x^n))/(b*n))*(d*(a+b*log(c*x^n)))^p/(e^(3*a/(b*n))*(c*x^n)^(3/n)*(-(3-b*d*n)*(a+b*log(c*x^n))/(b*n))^p)`},
	{"8.86", 196, `x*GAMMA(p,d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n", "p"}, `1/2*x^2*GAMMA(p,d*(a+b*log(c*x^n)))-1/2*x^2*GAMMA(p,-(2-b*d*n)*(a+b*log(c*x^n))/(b*n))*(d*(a+b*log(c*x^n)))^p/(e^(2*a/(b*n))*(c*x^n)^(2/n)*(-(2-b*d*n)*(a+b*log(c*x^n))/(b*n))^p)`},
	{"8.86", 197, `GAMMA(p,d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "n", "p"}, `x*GAMMA(p,d*(a+b*log(c*x^n)))-x*GAMMA(p,-(1-b*d*n)*(a+b*log(c*x^n))/(b*n))*(d*(a+b*log(c*x^n)))^p/(e^(a/(b*n))*(c*x^n)^(1/n)*(-(1-b*d*n)*(a+b*log(c*x^n))/(b*n))^p)`},
	{"8.86", 199, `GAMMA(p,d*(a+b*log(c*x^n)))/x^2`, []string{"a", "b", "c", "d", "n", "p"}, `-GAMMA(p,d*(a+b*log(c*x^n)))/x+e^(a/(b*n))*(c*x^n)^(1/n)*GAMMA(p,(1+b*d*n)*(a+b*log(c*x^n))/(b*n))*(d*(a+b*log(c*x^n)))^p/(x*((1+b*d*n)*(a+b*log(c*x^n))/(b*n))^p)`},
	{"8.86", 200, `GAMMA(p,d*(a+b*log(c*x^n)))/x^3`, []string{"a", "b", "c", "d", "n", "p"}, `-1/2*GAMMA(p,d*(a+b*log(c*x^n)))/x^2+1/2*e^(2*a/(b*n))*(c*x^n)^(2/n)*GAMMA(p,(2+b*d*n)*(a+b*log(c*x^n))/(b*n))*(d*(a+b*log(c*x^n)))^p/(x^2*((2+b*d*n)*(a+b*log(c*x^n))/(b*n))^p)`},
	{"8.86", 201, `(e*x)^m*GAMMA(p,d*(a+b*log(c*x^n)))`, []string{"a", "b", "c", "d", "e", "m", "n", "p"}, `(e*x)^(1+m)*GAMMA(p,d*(a+b*log(c*x^n)))/(e*(1+m))-(e*x)^(1+m)*GAMMA(p,-(1+m-b*d*n)*(a+b*log(c*x^n))/(b*n))*(d*(a+b*log(c*x^n)))^p/(e^(a*(1+m)/(b*n))*e*(1+m)*(c*x^n)^((1+m)/n)*(-(1+m-b*d*n)*(a+b*log(c*x^n))/(b*n))^p)`},
}

// at9jm1Certify integrates the row and requires a certified answer whose 11/10 copy is refuted: a check that
// passed everything would pass the copy too.
func at9jm1Certify(t *testing.T, integrand string, params []string, expected string) {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Errorf("%s: %v", integrand, err)
		return
	}
	if IsNoElementaryAnswerOutput(answer) || strings.Contains(answer, "Non-elementary") {
		t.Errorf("%s: no answer: %s", integrand, answer)
		return
	}
	if !RubiResultEquivalent(integrand, "x", answer, expected) {
		t.Errorf("%s: answer not certified: %s", integrand, answer)
		return
	}
	if RubiResultEquivalent(integrand, "x", "(11/10)*("+answer+")", expected) {
		t.Errorf("%s: an 11/10 copy of the answer was accepted", integrand)
	}
}

// Every row of the family is answered and certified against the integrand. RUBI's own answer is certified by
// the same check, so the check reads these functions at the rows' arguments (the Fresnel rows needed
// cmplxFresnelMaxAbs).
func TestRubiB18LogArgumentAt9jm1Rows(t *testing.T) {
	for _, row := range at9jm1Rows {
		at9jm1Certify(t, row.integrand, row.params, row.expected)
		if ver, ok := inverseTrigSubstitutionCheck(row.integrand, row.expected, "x"); !ok {
			details := ""
			if ver != nil {
				details = ver.Details
			}
			t.Errorf("%s %d: RUBI's answer is not certified: %s", row.suite, row.line, details)
		}
	}
}

// The general rule beyond the rows: other powers of x, other parameter shapes, numeric coefficients, a sign
// flip of the logarithm's coefficient, and the twins that passed before these routes.
func TestRubiB18LogArgumentAt9jm1Variations(t *testing.T) {
	for _, row := range []struct {
		integrand string
		params    []string
	}{
		{"x^3*Si(a+b*log(x))", []string{"a", "b"}},
		{"x^5*Ei(d*(a+b*log(c*x^2)))", []string{"a", "b", "c", "d"}},
		{"Ci(a+b*log(c*x^3))/x^4", []string{"a", "b", "c"}},
		{"sqrt(x)*Shi(a+b*log(x))", []string{"a", "b"}},
		{"x^2*Chi(2+3*log(x))", nil},
		{"x*Chi(a-b*log(c*x^n))", []string{"a", "b", "c", "n"}},
		{"x^2*FresnelC(-d*(a+b*log(c*x^n)))", []string{"a", "b", "c", "d", "n"}},
		{"x*FresnelS(a+b*log(x))", []string{"a", "b"}},
		{"FresnelC(a+b*log(x))/x^2", []string{"a", "b"}},
		{"x^3*GAMMA(p,a+b*log(x))", []string{"a", "b", "p"}},
		{"(e*x)^(3/2)*GAMMA(p,d*(a+b*log(c*x^n)))", []string{"a", "b", "c", "d", "e", "n", "p"}},
		{"Si(d*(a+b*log(c*x^n)))/x^5", []string{"a", "b", "c", "d", "n"}},
		// Twins that passed before these routes and must keep passing.
		{"x*Ei(a+b*log(x))", []string{"a", "b"}},
		{"x*GAMMA(p,a+b*log(x))", []string{"a", "b", "p"}},
		{"FresnelS(a+b*log(x))/x", []string{"a", "b"}},
		{"Ei(d*(a+b*log(c*x^n)))/x", []string{"a", "b", "c", "d", "n"}},
		{"x^m*GAMMA(3,b*x)", []string{"b", "m"}},
		{"(c+d*x)^3*GAMMA(3,a+b*x)", []string{"a", "b", "c", "d"}},
		// The incomplete gamma function over an affine power base.
		{"(d*x)^m*GAMMA(4,b*x)", []string{"b", "d", "m"}},
		{"(c+d*x)^m*GAMMA(4,a+b*x)", []string{"a", "b", "c", "d", "m"}},
		{"(c+d*x)^(1/2)*GAMMA(3,a+b*x)", []string{"a", "b", "c", "d"}},
		{"(d*x)^(2/3)*GAMMA(2,b*x)", []string{"b", "d"}},
		{"(c-d*x)^m*GAMMA(2,a-b*x)", []string{"a", "b", "c", "d", "m"}},
	} {
		at9jm1Certify(t, row.integrand, row.params, "unrelated-reference")
	}
}

// The routes decline what they do not read.
func TestRubiB18LogArgumentAt9jm1Declines(t *testing.T) {
	opts := func(params ...string) *IntegrateOptions {
		return &IntegrateOptions{Params: params, AllowHeuristics: true}
	}
	for _, c := range []struct {
		integrand string
		params    []string
		why       string
	}{
		{"x*Ei(a+b*log(x))^2", []string{"a", "b"}, "a square of the atom"},
		{"x*li(a+b*log(x))", []string{"a", "b"}, "li is not a kind of the chart"},
		{"x*erf(a+b*log(x))", []string{"a", "b"}, "erf stays with the error-function chart"},
		{"x*Ei(a+b*log(x))*sin(x)", []string{"a", "b"}, "a cofactor that is no power of x"},
		{"x*Ei(a+b*log(x)^2)", []string{"a", "b"}, "an argument not affine in the logarithm"},
		{"x*Ei(a+b*log(x))*log(x)", []string{"a", "b"}, "a cofactor in the logarithm"},
		{"Ei(d*(a+b*log(c*x^n)))/x", []string{"a", "b", "c", "d", "n"}, "lam = 0 is derivative divides"},
		{"x*Ei(a+b*log(x))+x*Si(a+b*log(x))", []string{"a", "b"}, "two atoms"},
	} {
		if _, ok := logArgumentSpecialPreCoreOutcome(c.integrand, "x", opts(c.params...), nil); ok {
			t.Errorf("%s: the chart answered (%s)", c.integrand, c.why)
		}
	}
	if _, ok := logArgumentSpecialPreCoreOutcome("x*Ei(a+b*log(x))", "x", &IntegrateOptions{Params: []string{"a", "b"}}, nil); ok {
		t.Error("the chart ran with heuristics off")
	}
	for _, c := range []struct {
		integrand string
		params    []string
		why       string
	}{
		{"(c+d*x)^m*GAMMA(p,a+b*x)", []string{"a", "b", "c", "d", "m", "p"}, "a symbolic order keeps the atom"},
		{"(c+d*x)^3*GAMMA(2,a+b*x)", []string{"a", "b", "c", "d"}, "an integer power"},
		{"x^m*GAMMA(3,b*x)", []string{"b", "m"}, "the base is the variable, which by parts reads"},
		{"(c+d*x)^m*(e+f*x)^k*GAMMA(2,a+b*x)", []string{"a", "b", "c", "d", "e", "f", "k", "m"}, "two bases"},
		{"(c+d*x^2)^m*GAMMA(2,a+b*x)", []string{"a", "b", "c", "d", "m"}, "a base that is not affine"},
	} {
		if _, ok := gammaAffinePowerBasePreCoreOutcome(c.integrand, "x", opts(c.params...), nil); ok {
			t.Errorf("%s: the affine power base route answered (%s)", c.integrand, c.why)
		}
	}
}

// Rows other routes answered before keep their routes: order 1 stays with the pre-core by-parts route,
// F(...)/x with derivative divides, and x*GAMMA(p, a+b*log(x)) with the pre-core by-parts route.
func TestRubiB18LogArgumentAt9jm1KeepsEarlierRoutes(t *testing.T) {
	for _, c := range []struct {
		integrand string
		params    []string
		method    string
	}{
		{"(c+d*x)^m*GAMMA(1,a+b*x)", []string{"a", "b", "c", "d", "m"}, "special-function-by-parts"},
		{"(d*x)^m*GAMMA(1,b*x)", []string{"b", "d", "m"}, "special-function-by-parts"},
		{"Ei(d*(a+b*log(c*x^n)))/x", []string{"a", "b", "c", "d", "n"}, "derivative-divides"},
		{"FresnelS(d*(a+b*log(c*x^n)))/x", []string{"a", "b", "c", "d", "n"}, "derivative-divides"},
		{"x*GAMMA(p,a+b*log(x))", []string{"a", "b", "p"}, "special-function-by-parts"},
	} {
		out, err := IntegrateExpr(c.integrand, "x", &IntegrateOptions{Params: c.params, AllowSplit: true, AllowHeuristics: true, Verify: true})
		if err != nil {
			t.Errorf("%s: %v", c.integrand, err)
			continue
		}
		method := ""
		if out.Certificate != nil {
			method = out.Certificate.Method
		}
		if !strings.Contains(method, c.method) {
			t.Errorf("%s: answered by %q, want %q", c.integrand, method, c.method)
		}
	}
}

// The by-parts engine asked in the chart's variable directly: exp(k*t) times Si, Ci, S and C of an affine
// argument, which it declined before (Euler's formula, then Ei and erf; expTrigMonomialPiece).
func TestSpecialFunctionByPartsExpTimesTrigIntegralsAt9jm1(t *testing.T) {
	for _, integrand := range []string{
		"exp(2*t)*Si(a+b*t)",
		"exp(k*t)*Ci(a+b*t)",
		"exp(-3*t)*FresnelS(a+b*t)",
		"exp(k*t)*FresnelC(b*t)",
		"exp(k*t)*Shi(a+b*t)",
		"exp(k*t)*Si(a+b*t)/(m+1)",
	} {
		parsed, ok := sfbpParse(integrand)
		if !ok {
			t.Fatalf("%s did not parse", integrand)
		}
		answer, ok := sfbpRun(parsed, "t", []string{"a", "b", "k", "m"})
		if !ok {
			t.Errorf("%s: declined", integrand)
			continue
		}
		if _, accepted := inverseTrigSubstitutionCheck(integrand, answer, "t"); !accepted {
			t.Errorf("%s: answer not certified: %s", integrand, answer)
		}
		if _, accepted := inverseTrigSubstitutionCheck(integrand, "(11/10)*("+answer+")", "t"); accepted {
			t.Errorf("%s: an 11/10 copy was certified", integrand)
		}
	}
}

// FresnelS and FresnelC evaluate up to |z| = cmplxFresnelMaxAbs, and their values there satisfy the defining
// derivatives S'(z) = sin(pi*z^2/2), C'(z) = cos(pi*z^2/2) (DLMF 7.2.7-7.2.8), by a central difference at a
// relative step: the series, not only its range, holds at large |z|.
func TestFresnelEvaluatorRangeAt9jm1(t *testing.T) {
	for _, z := range []complex128{complex(9, 2), complex(-6, 7), complex(0.5, 14), complex(20, 0.3)} {
		h := complex(1e-6*cmplx.Abs(z), 0)
		sPlus, ok1 := cmplxFresnelS(z + h)
		sMinus, ok2 := cmplxFresnelS(z - h)
		cPlus, ok3 := cmplxFresnelC(z + h)
		cMinus, ok4 := cmplxFresnelC(z - h)
		if !ok1 || !ok2 || !ok3 || !ok4 {
			t.Fatalf("Fresnel at %v out of range", z)
		}
		w := complex(math.Pi/2, 0) * z * z
		for _, c := range []struct {
			name      string
			got, want complex128
		}{
			{"S'", (sPlus - sMinus) / (2 * h), cmplx.Sin(w)},
			{"C'", (cPlus - cMinus) / (2 * h), cmplx.Cos(w)},
		} {
			if rel := cmplx.Abs(c.got-c.want) / cmplx.Abs(c.want); rel > 1e-5 {
				t.Errorf("%s(%v): difference quotient %v, want %v (relative error %.2e)", c.name, z, c.got, c.want, rel)
			}
		}
	}
	if _, ok := cmplxFresnelS(complex(cmplxFresnelMaxAbs+0.5, 0)); ok {
		t.Error("FresnelS evaluated beyond cmplxFresnelMaxAbs")
	}
}
