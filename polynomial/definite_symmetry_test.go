package polynomial

import "testing"

// Logarithms of sines and cosines, with a singular end, inside one quadrant and across a sign change, where
// the principal logarithm has the imaginary part pi.
func TestDefiniteLogSine(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"log(sin(x))", "0", "pi", "-pi*log(2)"},
		{"log(sin(x))", "0", "pi/2", "-pi*log(2)/2"},
		{"log(sin(x))", "pi/2", "0", "pi*log(2)/2"},
		{"log(cos(x))", "0", "pi/2", "-pi*log(2)/2"},
		{"log(tan(x))", "0", "pi/4", "-catalan"},
		{"log(tan(x))", "0", "pi/2", "0"},
		{"log(3*sin(x))", "0", "pi", "pi*log(3/2)"},
		{"log(1+cos(x))", "0", "pi", "-pi*log(2)"},
		{"log(1-sin(x))", "0", "pi/2", "-pi*log(2)/2 - 2*catalan"},
		{"log(sin(x)^2)", "0", "2*pi", "-4*pi*log(2)"},
		{"log(sin(x))", "0", "2*pi", "-2*pi*log(2) + i*pi^2"},
		{"log(-sin(x))", "0", "pi", "-pi*log(2) + i*pi^2"},
	}, false)
	requireNoValue(t, [][3]string{{"1/log(sin(x))", "0", "pi"}, {"log(sin(x))/sin(x)", "0", "pi/2"}, {"log(sin(x))", "0", "oo"}})
}

func TestDefiniteReflection(t *testing.T) {
	requireDefiniteValues(t, []definiteValueCase{
		{"x*sin(x)/(1+cos(x)^2)", "0", "pi", "pi^2/4"},
		{"x*sin(x)/(3+cos(x)^2)", "0", "pi", "pi^2/(6*sqrt(3))"},
	}, true)
	// The sum of the two halves of 1/x at the ends of [-1, 1] is 0, and the integral does not exist.
	requireNoValue(t, [][3]string{{"1/x", "-1", "1"}, {"x/sin(x)", "0", "pi"}, {"x*tan(x)", "0", "pi"}})
}

// Antiderivatives with polylogarithms whose argument crosses the cut (1, oo) between the bounds: the jump there is
// 2*pi*i*log(u)^(n-1)/(n-1)!, and not only that of the logarithm beside it.
func TestDefinitePolylogAcrossItsCut(t *testing.T) {
	for _, tc := range [][3]string{
		{"x*sin(x)/(1+cos(x)^2)", "0", "2"}, {"x/(5+4*sin(x))", "0", "3"}, {"x/(5+4*sin(x))", "-2", "5"},
		{"x/(2+cos(x))", "0", "4"}, {"x^2/(2+cos(x))", "1", "4"}, {"x^2/(5-4*sin(x))", "0", "3"},
	} {
		report, err := DefiniteIntegrateReport(tc[0], "x", tc[1], tc[2])
		if err != nil {
			t.Errorf("%q: %v", tc, err)
			continue
		}
		requireAgreesWithNIntegrate(t, tc[0], report.Value, tc[0], "x", tc[1], tc[2], nil)
	}
}
