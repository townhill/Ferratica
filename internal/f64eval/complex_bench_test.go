package f64eval

import "testing"

func BenchmarkComplexKernels(b *testing.B) {
	points := []complex128{1.2 + 0.7i, -3.1 + 2.2i, 0.4 - 3.9i, 9.5 + 14i, -20 + 5i, 60 - 30i}
	for _, expr := range []string{"(z-1)/(z^2+z+1)", "sin(z)", "tan(z)", "log(z)", "sqrt(z)", "asin(z)", "acosh(z)", "z^0.3", "gamma(z)", "loggamma(z)", "zeta(z)", "erf(z)", "besselj(0,z)", "besselj(5,z)"} {
		b.Run(expr, func(b *testing.B) {
			p, err := CompileComplexString(expr, []string{"z"}, nil)
			if err != nil {
				b.Fatal(err)
			}
			args := make([]complex128, 1)
			for i := range b.N {
				args[0] = points[i%len(points)]
				p.Eval(args)
			}
		})
	}
}
