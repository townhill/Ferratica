package polynomial

// RUBI 4.7.6 f^(a+b*x+c*x^2)*sin|cos(d+e*x+f*x^2)^n (Ferratica-o8us8.1): the second reading of the
// gaussian-mode-sum route, gtReader.quadraticTrig (integrate_gaussian_mode_sum.go, READING), which writes sin(q)
// and cos(q) for every q of degree <= 2 with symbolic coefficients as exp(+-i*q) (NIST Handbook 4.14.1, 4.14.2).

import (
	"fmt"
	"strings"
	"testing"
)

// o8us8eRubiRows is all 64 rows of the family (RUBI 4.7.6, TestRubiTrigFunctions47Miscellaneous475Parametric):
// the exponent shapes e^(x^2), e^x, f^(a+b*x), f^(a+c*x^2), f^(a+b*x+c*x^2), the trig argument shapes b*x, a+b*x,
// a+c*x^2, a+b*x+c*x^2, d+e*x+f*x^2, sin and cos, and the powers 1, 2, 3 (about 130 s in all on one core).
var o8us8eRubiRows = []struct {
	line      int
	integrand string
	params    []string
	expected  string
}{
	{56, "e^(x^2)*sin(b*x)", []string{"b", "e"},
		"1/4*i*e^(1/4*b^2)*erfi(1/2*(-i*b+2*x))*sqrt(pi)-1/4*i*e^(1/4*b^2)*erfi(1/2*(i*b+2*x))*sqrt(pi)"},
	{57, "e^(x^2)*cos(b*x)", []string{"b", "e"},
		"1/4*e^(1/4*b^2)*erfi(1/2*(-i*b+2*x))*sqrt(pi)+1/4*e^(1/4*b^2)*erfi(1/2*(i*b+2*x))*sqrt(pi)"},
	{58, "e^(x^2)*sin(a+b*x)", []string{"a", "b", "e"},
		"1/4*i*e^(-i*a+1/4*b^2)*erfi(1/2*(-i*b+2*x))*sqrt(pi)-1/4*i*e^(i*a+1/4*b^2)*erfi(1/2*(i*b+2*x))*sqrt(pi)"},
	{59, "e^(x^2)*cos(a+b*x)", []string{"a", "b", "e"},
		"1/4*e^(-i*a+1/4*b^2)*erfi(1/2*(-i*b+2*x))*sqrt(pi)+1/4*e^(i*a+1/4*b^2)*erfi(1/2*(i*b+2*x))*sqrt(pi)"},
	{73, "e^x*sin(a+c*x^2)", []string{"a", "c", "e"},
		"1/4*(-1)^(3/4)*e^(1/4*i*(4*a+1/c))*erf(1/2*(-1)^(1/4)*(1+2*i*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)+1/4*(-1)^(3/4)*erfi(1/2*(-1)^(1/4)*(1-2*i*c*x)/sqrt(c))*sqrt(pi)/(e^(1/4*i*(4*a+1/c))*sqrt(c))"},
	{74, "e^x*sin(a+b*x+c*x^2)", []string{"a", "b", "c", "e"},
		"1/4*(-1)^(3/4)*e^(1/4*i*(4*a+(1+i*b)^2/c))*erf(1/2*(-1)^(1/4)*(1+i*b+2*i*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)+1/4*(-1)^(3/4)*e^(-i*a+1/4*i*(i+b)^2/c)*erfi(1/2*(-1)^(1/4)*(1-i*b-2*i*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)"},
	{75, "e^(x^2)*sin(a+b*x)", []string{"a", "b", "e"},
		"1/4*i*e^(-i*a+1/4*b^2)*erfi(1/2*(-i*b+2*x))*sqrt(pi)-1/4*i*e^(i*a+1/4*b^2)*erfi(1/2*(i*b+2*x))*sqrt(pi)"},
	{76, "e^(x^2)*sin(a+c*x^2)", []string{"a", "c", "e"},
		"1/4*i*erfi(x*sqrt(1-i*c))*sqrt(pi)/(e^(i*a)*sqrt(1-i*c))-1/4*i*e^(i*a)*erfi(x*sqrt(1+i*c))*sqrt(pi)/sqrt(1+i*c)"},
	{77, "e^(x^2)*sin(a+b*x+c*x^2)", []string{"a", "b", "c", "e"},
		"-1/4*i*erfi(1/2*(i*b-2*(1-i*c)*x)/sqrt(1-i*c))*sqrt(pi)/(e^(i*(a-b^2/(4*i+4*c)))*sqrt(1-i*c))-1/4*i*e^(i*a+1/4*b^2/(1+i*c))*erfi(1/2*(i*b+2*(1+i*c)*x)/sqrt(1+i*c))*sqrt(pi)/sqrt(1+i*c)"},
	{78, "f^(a+b*x)*sin(d+f*x^2)", []string{"a", "b", "d", "f"},
		"1/4*(-1)^(3/4)*e^(1/4*i*(4*d+b^2*log(f)^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-1/4*(-1)^(3/4)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)/e^(1/4*i*(4*d+b^2*log(f)^2/f))"},
	{79, "f^(a+b*x)*sin(d+f*x^2)^2", []string{"a", "b", "d", "f"},
		"1/2*f^(a+b*x)/(b*log(f))+(1/16+1/16*i)*e^(2*i*d+1/8*i*b^2*log(f)^2/f)*f^(-1/2+a)*erf((1/4+1/4*i)*(4*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)+(1/16+1/16*i)*f^(-1/2+a)*erfi((1/4+1/4*i)*(4*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)/e^(1/8*i*(16*d+b^2*log(f)^2/f))"},
	{80, "f^(a+b*x)*sin(d+f*x^2)^3", []string{"a", "b", "d", "f"},
		"(1/16-1/16*i)*e^(3*i*d+1/12*i*b^2*log(f)^2/f)*f^(-1/2+a)*erf((1/2+1/2*i)*(6*i*f*x+b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)+(-1/16+1/16*i)*f^(-1/2+a)*erfi((1/2+1/2*i)*(6*i*f*x-b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)/e^(1/12*i*(36*d+b^2*log(f)^2/f))+3/16*(-1)^(3/4)*e^(1/4*i*(4*d+b^2*log(f)^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-3/16*(-1)^(3/4)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)/e^(1/4*i*(4*d+b^2*log(f)^2/f))"},
	{81, "f^(a+b*x)*sin(d+e*x+f*x^2)", []string{"a", "b", "d", "e", "f"},
		"1/4*(-1)^(3/4)*e^(1/4*i*(4*d+(i*e+b*log(f))^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(i*e+2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-1/4*(-1)^(3/4)*e^(-i*d+1/4*i*(e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(i*e+2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)"},
	{82, "f^(a+b*x)*sin(d+e*x+f*x^2)^2", []string{"a", "b", "d", "e", "f"},
		"1/2*f^(a+b*x)/(b*log(f))+(1/16+1/16*i)*e^(2*i*d+1/8*i*(2*i*e+b*log(f))^2/f)*f^(-1/2+a)*erf((1/4+1/4*i)*(2*i*e+4*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)+(1/16+1/16*i)*e^(-2*i*d+1/8*i*(2*e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi((1/4+1/4*i)*(2*i*e+4*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)"},
	{83, "f^(a+b*x)*sin(d+e*x+f*x^2)^3", []string{"a", "b", "d", "e", "f"},
		"(1/16-1/16*i)*e^(3*i*d+1/12*i*(3*i*e+b*log(f))^2/f)*f^(-1/2+a)*erf((1/2+1/2*i)*(3*i*e+6*i*f*x+b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)+(-1/16+1/16*i)*e^(-3*i*d+1/12*i*(3*e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi((1/2+1/2*i)*(3*i*e+6*i*f*x-b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)+3/16*(-1)^(3/4)*e^(1/4*i*(4*d+(i*e+b*log(f))^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(i*e+2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-3/16*(-1)^(3/4)*e^(-i*d+1/4*i*(e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(i*e+2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)"},
	{84, "f^(a+c*x^2)*sin(d+e*x)", []string{"a", "c", "d", "e", "f"},
		"1/4*i*e^(-i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/4*i*e^(i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{85, "f^(a+c*x^2)*sin(d+e*x)^2", []string{"a", "c", "d", "e", "f"},
		"-1/8*e^(-2*i*d+e^2/(c*log(f)))*f^a*erfi((-i*e+c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/8*e^(2*i*d+e^2/(c*log(f)))*f^a*erfi((i*e+c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/4*f^a*erfi(x*sqrt(c)*sqrt(log(f)))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{86, "f^(a+c*x^2)*sin(d+e*x)^3", []string{"a", "c", "d", "e", "f"},
		"3/16*i*e^(-i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/16*i*e^(-3*i*d+9/4*e^2/(c*log(f)))*f^a*erfi(1/2*(-3*i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-3/16*i*e^(i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/16*i*e^(3*i*d+9/4*e^2/(c*log(f)))*f^a*erfi(1/2*(3*i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{87, "f^(a+c*x^2)*sin(d+f*x^2)", []string{"a", "c", "d", "f"},
		"1/4*i*f^a*erf(x*sqrt(i*f-c*log(f)))*sqrt(pi)/(e^(i*d)*sqrt(i*f-c*log(f)))-1/4*i*e^(i*d)*f^a*erfi(x*sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{88, "f^(a+c*x^2)*sin(d+f*x^2)^2", []string{"a", "c", "d", "f"},
		"1/4*f^a*erfi(x*sqrt(c)*sqrt(log(f)))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/8*f^a*erf(x*sqrt(2*i*f-c*log(f)))*sqrt(pi)/(e^(2*i*d)*sqrt(2*i*f-c*log(f)))-1/8*e^(2*i*d)*f^a*erfi(x*sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{89, "f^(a+c*x^2)*sin(d+f*x^2)^3", []string{"a", "c", "d", "f"},
		"3/16*i*f^a*erf(x*sqrt(i*f-c*log(f)))*sqrt(pi)/(e^(i*d)*sqrt(i*f-c*log(f)))-1/16*i*f^a*erf(x*sqrt(3*i*f-c*log(f)))*sqrt(pi)/(e^(3*i*d)*sqrt(3*i*f-c*log(f)))-3/16*i*e^(i*d)*f^a*erfi(x*sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*i*e^(3*i*d)*f^a*erfi(x*sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{90, "f^(a+c*x^2)*sin(d+e*x+f*x^2)", []string{"a", "c", "d", "e", "f"},
		"1/4*i*e^(-i*d-e^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))-1/4*i*e^(i*d+e^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{91, "f^(a+c*x^2)*sin(d+e*x+f*x^2)^2", []string{"a", "c", "d", "e", "f"},
		"1/4*f^a*erfi(x*sqrt(c)*sqrt(log(f)))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/8*e^(-2*i*d-e^2/(2*i*f-c*log(f)))*f^a*erf((i*e+x*(2*i*f-c*log(f)))/sqrt(2*i*f-c*log(f)))*sqrt(pi)/sqrt(2*i*f-c*log(f))-1/8*e^(2*i*d+e^2/(2*i*f+c*log(f)))*f^a*erfi((i*e+x*(2*i*f+c*log(f)))/sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{92, "f^(a+c*x^2)*sin(d+e*x+f*x^2)^3", []string{"a", "c", "d", "e", "f"},
		"3/16*i*e^(-i*d-e^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))-1/16*i*e^(-3*i*d-9/4*e^2/(3*i*f-c*log(f)))*f^a*erf(1/2*(3*i*e+2*x*(3*i*f-c*log(f)))/sqrt(3*i*f-c*log(f)))*sqrt(pi)/sqrt(3*i*f-c*log(f))-3/16*i*e^(i*d+e^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*i*e^(3*i*d+9/4*e^2/(3*i*f+c*log(f)))*f^a*erfi(1/2*(3*i*e+2*x*(3*i*f+c*log(f)))/sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{93, "f^(a+b*x+c*x^2)*sin(d+e*x)", []string{"a", "b", "c", "d", "e", "f"},
		"1/4*i*e^(-i*d+1/4*(e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/4*i*e^(i*d+1/4*(e-i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{94, "f^(a+b*x+c*x^2)*sin(d+e*x)^2", []string{"a", "b", "c", "d", "e", "f"},
		"-1/8*e^(-2*i*d+1/4*(2*e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-2*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/8*e^(2*i*d-1/4*(2*i*e+b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(2*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/4*f^(a-1/4*b^2/c)*erfi(1/2*(b+2*c*x)*sqrt(log(f))/sqrt(c))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{95, "f^(a+b*x+c*x^2)*sin(d+e*x)^3", []string{"a", "b", "c", "d", "e", "f"},
		"3/16*i*e^(-i*d+1/4*(e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/16*i*e^(-3*i*d+1/4*(3*e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-3*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-3/16*i*e^(i*d+1/4*(e-i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/16*i*e^(3*i*d-1/4*(3*i*e+b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(3*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{96, "f^(a+b*x+c*x^2)*sin(d+f*x^2)", []string{"a", "b", "c", "d", "f"},
		"-1/4*i*e^(-i*d+b^2*log(f)^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))-1/4*i*e^(i*d-b^2*log(f)^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{97, "f^(a+b*x+c*x^2)*sin(d+f*x^2)^2", []string{"a", "b", "c", "d", "f"},
		"1/4*f^(a-1/4*b^2/c)*erfi(1/2*(b+2*c*x)*sqrt(log(f))/sqrt(c))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/8*e^(-2*i*d+b^2*log(f)^2/(8*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(2*i*f-c*log(f)))/sqrt(2*i*f-c*log(f)))*sqrt(pi)/sqrt(2*i*f-c*log(f))-1/8*e^(2*i*d-b^2*log(f)^2/(8*i*f+4*c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(2*i*f+c*log(f)))/sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{98, "f^(a+b*x+c*x^2)*sin(d+f*x^2)^3", []string{"a", "b", "c", "d", "f"},
		"-3/16*i*e^(-i*d+b^2*log(f)^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))+1/16*i*e^(-3*i*d+b^2*log(f)^2/(12*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(3*i*f-c*log(f)))/sqrt(3*i*f-c*log(f)))*sqrt(pi)/sqrt(3*i*f-c*log(f))-3/16*i*e^(i*d-b^2*log(f)^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*i*e^(3*i*d-1/4*b^2*log(f)^2/(3*i*f+c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(3*i*f+c*log(f)))/sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{99, "f^(a+b*x+c*x^2)*sin(d+e*x+f*x^2)", []string{"a", "b", "c", "d", "e", "f"},
		"1/4*i*e^(-i*d-(e+i*b*log(f))^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e-b*log(f)+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))-1/4*i*e^(i*d+(e-i*b*log(f))^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{100, "f^(a+b*x+c*x^2)*sin(d+e*x+f*x^2)^2", []string{"a", "b", "c", "d", "e", "f"},
		"1/4*f^(a-1/4*b^2/c)*erfi(1/2*(b+2*c*x)*sqrt(log(f))/sqrt(c))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/8*e^(-2*i*d-(2*e+i*b*log(f))^2/(8*i*f-4*c*log(f)))*f^a*erf(1/2*(2*i*e-b*log(f)+2*x*(2*i*f-c*log(f)))/sqrt(2*i*f-c*log(f)))*sqrt(pi)/sqrt(2*i*f-c*log(f))-1/8*e^(2*i*d+(2*e-i*b*log(f))^2/(8*i*f+4*c*log(f)))*f^a*erfi(1/2*(2*i*e+b*log(f)+2*x*(2*i*f+c*log(f)))/sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{101, "f^(a+b*x+c*x^2)*sin(d+e*x+f*x^2)^3", []string{"a", "b", "c", "d", "e", "f"},
		"3/16*i*e^(-i*d-(e+i*b*log(f))^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e-b*log(f)+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))-1/16*i*e^(-3*i*d-1/4*(3*e+i*b*log(f))^2/(3*i*f-c*log(f)))*f^a*erf(1/2*(3*i*e-b*log(f)+2*x*(3*i*f-c*log(f)))/sqrt(3*i*f-c*log(f)))*sqrt(pi)/sqrt(3*i*f-c*log(f))-3/16*i*e^(i*d+(e-i*b*log(f))^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*i*e^(3*i*d-1/4*(3*i*e+b*log(f))^2/(3*i*f+c*log(f)))*f^a*erfi(1/2*(3*i*e+b*log(f)+2*x*(3*i*f+c*log(f)))/sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{102, "f^(a+b*x+c*x^2)*sin(a+b*x+e*x^2)", []string{"a", "b", "c", "e", "f"},
		"-1/4*i*erf(1/2*(-b*(i-log(f))-2*x*(i*e-c*log(f)))/sqrt(i*e-c*log(f)))*sqrt(pi)/(e^((i-log(f))*(a-b^2*(i-log(f))/(4*i*e-4*c*log(f))))*sqrt(i*e-c*log(f)))-1/4*i*e^((i+log(f))*(a-b^2*(i+log(f))/(4*i*e+4*c*log(f))))*erfi(1/2*(b*(i+log(f))+2*x*(i*e+c*log(f)))/sqrt(i*e+c*log(f)))*sqrt(pi)/sqrt(i*e+c*log(f))"},
	{104, "e^x*cos(a+c*x^2)", []string{"a", "c", "e"},
		"-1/4*(-1)^(1/4)*e^(1/4*i*(4*a+1/c))*erf(1/2*(-1)^(1/4)*(1+2*i*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)+1/4*(-1)^(1/4)*erfi(1/2*(-1)^(1/4)*(1-2*i*c*x)/sqrt(c))*sqrt(pi)/(e^(1/4*i*(4*a+1/c))*sqrt(c))"},
	{105, "e^x*cos(a+b*x+c*x^2)", []string{"a", "b", "c", "e"},
		"-1/4*(-1)^(1/4)*e^(1/4*i*(4*a+(1+i*b)^2/c))*erf(1/2*(-1)^(1/4)*(1+i*b+2*i*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)+1/4*(-1)^(1/4)*e^(-i*a+1/4*i*(i+b)^2/c)*erfi(1/2*(-1)^(1/4)*(1-i*b-2*i*c*x)/sqrt(c))*sqrt(pi)/sqrt(c)"},
	{106, "e^(x^2)*cos(a+b*x)", []string{"a", "b", "e"},
		"1/4*e^(-i*a+1/4*b^2)*erfi(1/2*(-i*b+2*x))*sqrt(pi)+1/4*e^(i*a+1/4*b^2)*erfi(1/2*(i*b+2*x))*sqrt(pi)"},
	{107, "e^(x^2)*cos(a+c*x^2)", []string{"a", "c", "e"},
		"1/4*erfi(x*sqrt(1-i*c))*sqrt(pi)/(e^(i*a)*sqrt(1-i*c))+1/4*e^(i*a)*erfi(x*sqrt(1+i*c))*sqrt(pi)/sqrt(1+i*c)"},
	{108, "e^(x^2)*cos(a+b*x+c*x^2)", []string{"a", "b", "c", "e"},
		"-1/4*erfi(1/2*(i*b-2*(1-i*c)*x)/sqrt(1-i*c))*sqrt(pi)/(e^(i*(a-b^2/(4*i+4*c)))*sqrt(1-i*c))+1/4*e^(i*a+1/4*b^2/(1+i*c))*erfi(1/2*(i*b+2*(1+i*c)*x)/sqrt(1+i*c))*sqrt(pi)/sqrt(1+i*c)"},
	{109, "f^(a+b*x)*cos(d+f*x^2)", []string{"a", "b", "d", "f"},
		"-1/4*(-1)^(1/4)*e^(1/4*i*(4*d+b^2*log(f)^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-1/4*(-1)^(1/4)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)/e^(1/4*i*(4*d+b^2*log(f)^2/f))"},
	{110, "f^(a+b*x)*cos(d+f*x^2)^2", []string{"a", "b", "d", "f"},
		"1/2*f^(a+b*x)/(b*log(f))+(-1/16-1/16*i)*e^(2*i*d+1/8*i*b^2*log(f)^2/f)*f^(-1/2+a)*erf((1/4+1/4*i)*(4*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)+(-1/16-1/16*i)*f^(-1/2+a)*erfi((1/4+1/4*i)*(4*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)/e^(1/8*i*(16*d+b^2*log(f)^2/f))"},
	{111, "f^(a+b*x)*cos(d+f*x^2)^3", []string{"a", "b", "d", "f"},
		"(-1/16-1/16*i)*e^(3*i*d+1/12*i*b^2*log(f)^2/f)*f^(-1/2+a)*erf((1/2+1/2*i)*(6*i*f*x+b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)+(-1/16-1/16*i)*f^(-1/2+a)*erfi((1/2+1/2*i)*(6*i*f*x-b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)/e^(1/12*i*(36*d+b^2*log(f)^2/f))-3/16*(-1)^(1/4)*e^(1/4*i*(4*d+b^2*log(f)^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-3/16*(-1)^(1/4)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)/e^(1/4*i*(4*d+b^2*log(f)^2/f))"},
	{112, "f^(a+b*x)*cos(d+e*x+f*x^2)", []string{"a", "b", "d", "e", "f"},
		"-1/4*(-1)^(1/4)*e^(1/4*i*(4*d+(i*e+b*log(f))^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(i*e+2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-1/4*(-1)^(1/4)*e^(-i*d+1/4*i*(e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(i*e+2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)"},
	{113, "f^(a+b*x)*cos(d+e*x+f*x^2)^2", []string{"a", "b", "d", "e", "f"},
		"1/2*f^(a+b*x)/(b*log(f))+(-1/16-1/16*i)*e^(2*i*d+1/8*i*(2*i*e+b*log(f))^2/f)*f^(-1/2+a)*erf((1/4+1/4*i)*(2*i*e+4*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)+(-1/16-1/16*i)*e^(-2*i*d+1/8*i*(2*e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi((1/4+1/4*i)*(2*i*e+4*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)"},
	{114, "f^(a+b*x)*cos(d+e*x+f*x^2)^3", []string{"a", "b", "d", "e", "f"},
		"(-1/16-1/16*i)*e^(3*i*d+1/12*i*(3*i*e+b*log(f))^2/f)*f^(-1/2+a)*erf((1/2+1/2*i)*(3*i*e+6*i*f*x+b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)+(-1/16-1/16*i)*e^(-3*i*d+1/12*i*(3*e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi((1/2+1/2*i)*(3*i*e+6*i*f*x-b*log(f))/(sqrt(6)*sqrt(f)))*sqrt(1/6*pi)-3/16*(-1)^(1/4)*e^(1/4*i*(4*d+(i*e+b*log(f))^2/f))*f^(-1/2+a)*erf(1/2*(-1)^(1/4)*(i*e+2*i*f*x+b*log(f))/sqrt(f))*sqrt(pi)-3/16*(-1)^(1/4)*e^(-i*d+1/4*i*(e+i*b*log(f))^2/f)*f^(-1/2+a)*erfi(1/2*(-1)^(1/4)*(i*e+2*i*f*x-b*log(f))/sqrt(f))*sqrt(pi)"},
	{115, "f^(a+c*x^2)*cos(d+e*x)", []string{"a", "c", "d", "e", "f"},
		"1/4*e^(-i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/4*e^(i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{116, "f^(a+c*x^2)*cos(d+e*x)^2", []string{"a", "c", "d", "e", "f"},
		"1/8*e^(-2*i*d+e^2/(c*log(f)))*f^a*erfi((-i*e+c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/8*e^(2*i*d+e^2/(c*log(f)))*f^a*erfi((i*e+c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/4*f^a*erfi(x*sqrt(c)*sqrt(log(f)))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{117, "f^(a+c*x^2)*cos(d+e*x)^3", []string{"a", "c", "d", "e", "f"},
		"3/16*e^(-i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/16*e^(-3*i*d+9/4*e^2/(c*log(f)))*f^a*erfi(1/2*(-3*i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+3/16*e^(i*d+1/4*e^2/(c*log(f)))*f^a*erfi(1/2*(i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/16*e^(3*i*d+9/4*e^2/(c*log(f)))*f^a*erfi(1/2*(3*i*e+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{118, "f^(a+c*x^2)*cos(d+f*x^2)", []string{"a", "c", "d", "f"},
		"1/4*f^a*erf(x*sqrt(i*f-c*log(f)))*sqrt(pi)/(e^(i*d)*sqrt(i*f-c*log(f)))+1/4*e^(i*d)*f^a*erfi(x*sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{119, "f^(a+c*x^2)*cos(d+f*x^2)^2", []string{"a", "c", "d", "f"},
		"1/4*f^a*erfi(x*sqrt(c)*sqrt(log(f)))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/8*f^a*erf(x*sqrt(2*i*f-c*log(f)))*sqrt(pi)/(e^(2*i*d)*sqrt(2*i*f-c*log(f)))+1/8*e^(2*i*d)*f^a*erfi(x*sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{120, "f^(a+c*x^2)*cos(d+f*x^2)^3", []string{"a", "c", "d", "f"},
		"3/16*f^a*erf(x*sqrt(i*f-c*log(f)))*sqrt(pi)/(e^(i*d)*sqrt(i*f-c*log(f)))+1/16*f^a*erf(x*sqrt(3*i*f-c*log(f)))*sqrt(pi)/(e^(3*i*d)*sqrt(3*i*f-c*log(f)))+3/16*e^(i*d)*f^a*erfi(x*sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*e^(3*i*d)*f^a*erfi(x*sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{121, "f^(a+c*x^2)*cos(d+e*x+f*x^2)", []string{"a", "c", "d", "e", "f"},
		"1/4*e^(-i*d-e^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))+1/4*e^(i*d+e^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{122, "f^(a+c*x^2)*cos(d+e*x+f*x^2)^2", []string{"a", "c", "d", "e", "f"},
		"1/4*f^a*erfi(x*sqrt(c)*sqrt(log(f)))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/8*e^(-2*i*d-e^2/(2*i*f-c*log(f)))*f^a*erf((i*e+x*(2*i*f-c*log(f)))/sqrt(2*i*f-c*log(f)))*sqrt(pi)/sqrt(2*i*f-c*log(f))+1/8*e^(2*i*d+e^2/(2*i*f+c*log(f)))*f^a*erfi((i*e+x*(2*i*f+c*log(f)))/sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{123, "f^(a+c*x^2)*cos(d+e*x+f*x^2)^3", []string{"a", "c", "d", "e", "f"},
		"3/16*e^(-i*d-e^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))+1/16*e^(-3*i*d-9/4*e^2/(3*i*f-c*log(f)))*f^a*erf(1/2*(3*i*e+2*x*(3*i*f-c*log(f)))/sqrt(3*i*f-c*log(f)))*sqrt(pi)/sqrt(3*i*f-c*log(f))+3/16*e^(i*d+e^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*e^(3*i*d+9/4*e^2/(3*i*f+c*log(f)))*f^a*erfi(1/2*(3*i*e+2*x*(3*i*f+c*log(f)))/sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{124, "f^(a+b*x+c*x^2)*cos(d+e*x)", []string{"a", "b", "c", "d", "e", "f"},
		"1/4*e^(-i*d+1/4*(e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/4*e^(i*d+1/4*(e-i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{125, "f^(a+b*x+c*x^2)*cos(d+e*x)^2", []string{"a", "b", "c", "d", "e", "f"},
		"1/8*e^(-2*i*d+1/4*(2*e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-2*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/8*e^(2*i*d-1/4*(2*i*e+b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(2*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/4*f^(a-1/4*b^2/c)*erfi(1/2*(b+2*c*x)*sqrt(log(f))/sqrt(c))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{126, "f^(a+b*x+c*x^2)*cos(d+e*x)^3", []string{"a", "b", "c", "d", "e", "f"},
		"3/16*e^(-i*d+1/4*(e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/16*e^(-3*i*d+1/4*(3*e+i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(-3*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+3/16*e^(i*d+1/4*(e-i*b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/16*e^(3*i*d-1/4*(3*i*e+b*log(f))^2/(c*log(f)))*f^a*erfi(1/2*(3*i*e+b*log(f)+2*c*x*log(f))/(sqrt(c)*sqrt(log(f))))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))"},
	{127, "f^(a+b*x+c*x^2)*cos(d+f*x^2)", []string{"a", "b", "c", "d", "f"},
		"-1/4*e^(-i*d+b^2*log(f)^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))+1/4*e^(i*d-b^2*log(f)^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{128, "f^(a+b*x+c*x^2)*cos(d+f*x^2)^2", []string{"a", "b", "c", "d", "f"},
		"1/4*f^(a-1/4*b^2/c)*erfi(1/2*(b+2*c*x)*sqrt(log(f))/sqrt(c))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))-1/8*e^(-2*i*d+b^2*log(f)^2/(8*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(2*i*f-c*log(f)))/sqrt(2*i*f-c*log(f)))*sqrt(pi)/sqrt(2*i*f-c*log(f))+1/8*e^(2*i*d-b^2*log(f)^2/(8*i*f+4*c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(2*i*f+c*log(f)))/sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{129, "f^(a+b*x+c*x^2)*cos(d+f*x^2)^3", []string{"a", "b", "c", "d", "f"},
		"-3/16*e^(-i*d+b^2*log(f)^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))-1/16*e^(-3*i*d+b^2*log(f)^2/(12*i*f-4*c*log(f)))*f^a*erf(1/2*(b*log(f)-2*x*(3*i*f-c*log(f)))/sqrt(3*i*f-c*log(f)))*sqrt(pi)/sqrt(3*i*f-c*log(f))+3/16*e^(i*d-b^2*log(f)^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*e^(3*i*d-1/4*b^2*log(f)^2/(3*i*f+c*log(f)))*f^a*erfi(1/2*(b*log(f)+2*x*(3*i*f+c*log(f)))/sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{130, "f^(a+b*x+c*x^2)*cos(d+e*x+f*x^2)", []string{"a", "b", "c", "d", "e", "f"},
		"1/4*e^(-i*d-(e+i*b*log(f))^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e-b*log(f)+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))+1/4*e^(i*d+(e-i*b*log(f))^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))"},
	{131, "f^(a+b*x+c*x^2)*cos(d+e*x+f*x^2)^2", []string{"a", "b", "c", "d", "e", "f"},
		"1/4*f^(a-1/4*b^2/c)*erfi(1/2*(b+2*c*x)*sqrt(log(f))/sqrt(c))*sqrt(pi)/(sqrt(c)*sqrt(log(f)))+1/8*e^(-2*i*d-(2*e+i*b*log(f))^2/(8*i*f-4*c*log(f)))*f^a*erf(1/2*(2*i*e-b*log(f)+2*x*(2*i*f-c*log(f)))/sqrt(2*i*f-c*log(f)))*sqrt(pi)/sqrt(2*i*f-c*log(f))+1/8*e^(2*i*d+(2*e-i*b*log(f))^2/(8*i*f+4*c*log(f)))*f^a*erfi(1/2*(2*i*e+b*log(f)+2*x*(2*i*f+c*log(f)))/sqrt(2*i*f+c*log(f)))*sqrt(pi)/sqrt(2*i*f+c*log(f))"},
	{132, "f^(a+b*x+c*x^2)*cos(d+e*x+f*x^2)^3", []string{"a", "b", "c", "d", "e", "f"},
		"3/16*e^(-i*d-(e+i*b*log(f))^2/(4*i*f-4*c*log(f)))*f^a*erf(1/2*(i*e-b*log(f)+2*x*(i*f-c*log(f)))/sqrt(i*f-c*log(f)))*sqrt(pi)/sqrt(i*f-c*log(f))+1/16*e^(-3*i*d-1/4*(3*e+i*b*log(f))^2/(3*i*f-c*log(f)))*f^a*erf(1/2*(3*i*e-b*log(f)+2*x*(3*i*f-c*log(f)))/sqrt(3*i*f-c*log(f)))*sqrt(pi)/sqrt(3*i*f-c*log(f))+3/16*e^(i*d+(e-i*b*log(f))^2/(4*i*f+4*c*log(f)))*f^a*erfi(1/2*(i*e+b*log(f)+2*x*(i*f+c*log(f)))/sqrt(i*f+c*log(f)))*sqrt(pi)/sqrt(i*f+c*log(f))+1/16*e^(3*i*d-1/4*(3*i*e+b*log(f))^2/(3*i*f+c*log(f)))*f^a*erfi(1/2*(3*i*e+b*log(f)+2*x*(3*i*f+c*log(f)))/sqrt(3*i*f+c*log(f)))*sqrt(pi)/sqrt(3*i*f+c*log(f))"},
	{133, "f^(a+b*x+c*x^2)*cos(a+b*x+e*x^2)", []string{"a", "b", "c", "e", "f"},
		"-1/4*erf(1/2*(-b*(i-log(f))-2*x*(i*e-c*log(f)))/sqrt(i*e-c*log(f)))*sqrt(pi)/(e^((i-log(f))*(a-b^2*(i-log(f))/(4*i*e-4*c*log(f))))*sqrt(i*e-c*log(f)))+1/4*e^((i+log(f))*(a-b^2*(i+log(f))/(4*i*e+4*c*log(f))))*erfi(1/2*(b*(i+log(f))+2*x*(i*e+c*log(f)))/sqrt(i*e+c*log(f)))*sqrt(pi)/sqrt(i*e+c*log(f))"},
}

func TestRubiB14GaussianTrigRowsO8us8e(t *testing.T) {
	for _, row := range o8us8eRubiRows {
		row := row
		t.Run(fmt.Sprintf("line%d", row.line), func(t *testing.T) {
			answer, err := IntegrateStringWithParams(row.integrand, "x", row.params)
			if err != nil {
				t.Fatalf("%s: %v", row.integrand, err)
			}
			if isNonElementaryOutputString(answer) || strings.Contains(answer, UndecidedIntegralText) {
				t.Fatalf("%s: no answer: %s", row.integrand, answer)
			}
			if !RubiResultEquivalent(row.integrand, "x", answer, row.expected) {
				t.Fatalf("%s: %s is not certified equivalent to RUBI's %s", row.integrand, answer, row.expected)
			}
		})
	}
}

// o8us8eAssertCertified integrates integrand, certifies the answer against it by complex AD, and checks that the
// 1001/1000 and 11/10 copies of the answer are refuted.
func o8us8eAssertCertified(t *testing.T, integrand string, params []string) string {
	t.Helper()
	answer, err := IntegrateStringWithParams(integrand, "x", params)
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if isNonElementaryOutputString(answer) || strings.Contains(answer, UndecidedIntegralText) {
		t.Fatalf("%s: no answer: %s", integrand, answer)
	}
	if v := verifyHypergeometricAnswerByComplexAD(integrand, answer, "x"); !v.Certifies() {
		t.Fatalf("%s: complex AD does not certify %s: %+v", integrand, answer, v)
	}
	for _, factor := range []string{"1001/1000", "11/10"} {
		if v := verifyHypergeometricAnswerByComplexAD(integrand, "("+factor+")*("+answer+")", "x"); v.Certifies() {
			t.Fatalf("%s: the %s control certified", integrand, factor)
		}
	}
	return answer
}

// Variations the rule covers beyond the RUBI rows: numeric instances, a negative-definite Gaussian, a cube with
// linear and quadratic parts, a symbolic A without a logarithm, a sign flip, a fourth power, a polynomial factor
// (the linear-term rule with a complex symbolic B), and a rational frequency next to a symbolic one (both read
// into q by the second reading).
func TestGaussianTrigVariationsO8us8e(t *testing.T) {
	for _, tc := range []struct {
		integrand string
		params    []string
	}{
		{"2^(x^2+x)*sin(3+x^2)^2", nil},
		{"exp(-x^2)*cos(1+2*x)", nil},
		{"2^(1-x^2)*sin(x+x^2)", nil},
		{"exp(x-2*x^2)*cos(1-x+x^2)^3", nil},
		{"exp(c*x^2)*sin(a+b*x)", []string{"a", "b", "c"}},
		{"e^(-x^2)*sin(a-b*x)", []string{"a", "b", "e"}},
		{"f^(a+c*x^2)*cos(d+e*x)^4", []string{"a", "c", "d", "e", "f"}},
		{"x*e^(x^2)*sin(a+b*x)", []string{"a", "b", "e"}},
		{"exp(x^2)*sin(x)*cos(a+b*x)", []string{"a", "b"}},
	} {
		tc := tc
		t.Run(tc.integrand, func(t *testing.T) {
			t.Logf("%s -> %s", tc.integrand, o8us8eAssertCertified(t, tc.integrand, tc.params))
		})
	}
}

// The second reading takes sin and cos of a polynomial of degree <= 2 only: exp(x^2)*sin(x^3) is not a sum of
// Gaussian modes, and the route declines it (a decline, not a verdict).
func TestGaussianModeSumDeclinesCubicTrigArgumentO8us8e(t *testing.T) {
	for _, in := range []string{"exp(x^2)*sin(x^3)", "e^(x^2)*cos(a+b*x^3)", "f^(a+c*x^2)*sin(d+e*x+f*x^3)^2"} {
		parsed := mustParseExpr(t, in)
		if _, ok := (gtReader{t: "x", wide: true, quadraticTrig: true}).modes(parsed); ok {
			t.Errorf("%s: read as a sum of modes", in)
		}
		if answer, ok := gaussianModeSumAnswer(parsed, "x"); ok {
			t.Errorf("%s: gaussian-mode-sum answered %s", in, answer)
		}
		if out, ok := gaussianModeSumFallbackOutcome(in, "x", nil, nil, nil); ok {
			t.Errorf("%s: the route answered %+v", in, out)
		}
	}
}

// sin(q)^2 = 1/2 - exp(2i*q)/4 - exp(-2i*q)/4: the opposite exponents of the cross terms cancel exactly in
// gtScalar.add, leaving three modes, the constant one with q = 0.
func TestQuadraticTrigSquareCancelsCrossModesO8us8e(t *testing.T) {
	sum, ok := (gtReader{t: "x", wide: true, quadraticTrig: true}).modes(mustParseExpr(t, "sin(d+e*x+f*x^2)^2"))
	if !ok {
		t.Fatal("sin(d+e*x+f*x^2)^2 not read")
	}
	modes := sum.list()
	if len(modes) != 3 {
		t.Fatalf("%d modes, want 3", len(modes))
	}
	constant := 0
	for _, m := range modes {
		if m.k.Sign() != 0 {
			t.Errorf("mode %s has a rational frequency; quadraticTrig keeps every frequency in q", m.key())
		}
		if m.q[0].zero() && m.q[1].zero() && m.q[2].zero() {
			constant++
			if m.c.re.RatString() != "1/2" || m.c.im.Sign() != 0 {
				t.Errorf("constant mode coefficient %s + %s*i, want 1/2", m.c.re.RatString(), m.c.im.RatString())
			}
		} else if m.c.re.RatString() != "-1/4" || m.c.im.Sign() != 0 {
			t.Errorf("mode %s coefficient %s + %s*i, want -1/4", m.key(), m.c.re.RatString(), m.c.im.RatString())
		}
	}
	if constant != 1 {
		t.Errorf("%d constant modes, want 1", constant)
	}
}
