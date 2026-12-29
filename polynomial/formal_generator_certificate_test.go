package polynomial

import "testing"

func TestFormalGeneratorCertificateAccepts(t *testing.T) {
	for _, tc := range [][2]string{
		{"sqrt(x^2+1)*log(exp(x)+x)", ""},
		{"sqrt(x^2+1)*exp(sqrt(log(x)+x))", ""},
		{"sqrt(sqrt(x)+1)*log(exp(sqrt(sqrt(x)+1))+x)", ""},
		{"-sqrt(x^4+x)/(log(exp(x)+x)+sqrt(x^4+x))", ""},
		{"exp(2*x)*sqrt(x)+exp(x/3)", ""},
		{"sqrt(x^3+1)*log(arctan(x)+x)", ""},
		{"sqrt(x+1)*log(tan(x)+x)", ""},
		{"sqrt(x+1)*log(sin(x)+x*cos(x))", "log(sin(x)+x*cos(x))/(2*sqrt(x+1))+sqrt(x+1)*(2*cos(x)-x*sin(x))/(sin(x)+x*cos(x))"},
		{"log(x+a)*exp(b*x)*sqrt(x+a)", ""},
		{"exp(2*sqrt(x))", "exp(sqrt(x))^2/sqrt(x)"},
		{"tan(x)*sqrt(x)", "sqrt(x)/cos(x)^2+sin(x)/(2*cos(x)*sqrt(x))"},
	} {
		answer, f := tc[0], tc[1]
		t.Run(answer, func(t *testing.T) {
			if f == "" {
				var err error
				if f, err = DifferentiateString(answer, "x"); err != nil {
					t.Fatal(err)
				}
			}
			if !formalGeneratorCertifies(answer, f, "x") {
				t.Errorf("not certified: d/dx %s = %s", answer, f)
			}
			if formalGeneratorCertifies(answer+"+x/1000000", f, "x") {
				t.Error("a wrong answer is certified")
			}
			if formalGeneratorCertifies("-("+answer+")", f, "x") {
				t.Error("the negated answer is certified")
			}
		})
	}
}

// Each pair is wrong, undefined, or right only on part of the plane.
func TestFormalGeneratorCertificateDeclines(t *testing.T) {
	for _, tc := range [][2]string{
		{"2*x*log(x)-2*x", "log(x^2)"},                         // off by 2*pi*i for x < 0
		{"arcsin(x)", "1/(sqrt(x-1)*sqrt(-1-x))"},              // sign
		{"x^2/2", "sqrt(x^2)"},                                 // sign
		{"x+1/(log(x^2)-2*log(x))-1/(log(x^2)-2*log(x))", "1"}, // undefined for x > 0
		{"x+0/(sqrt(x)*sqrt(x+1)-sqrt(x^2+x))", "1"},           // undefined for x > 0
		{"x+0/(exp(log(x))-x)", "1"},                           // undefined
		{"x+0/(sin(2*x)-2*sin(x)*cos(x))", "1"},                // undefined
		{"x+0/(tan(arctan(x))-x)", "1"},                        // undefined
		{"x+0/(log(6)-log(2)-log(3))", "1"},                    // undefined
		{"x+0/(sqrt(1-sin(x)^2)-cos(x))", "1"},                 // undefined where cos(x) > 0
		{"x+0/(sqrt(3+2*sqrt(2))-1-sqrt(2))", "1"},             // undefined
		{"x+0/(sqrt(x+1+2*sqrt(x))-1-sqrt(x))", "1"},           // undefined
		{"x+0/(x-x)", "1"},
		// sqrt(cos(x)^2) = |cos(x)| on the real line.
		{"sin(x)", "sqrt(1-sin(x)^2)"},
		{"sin(x)", "sqrt(cos(x)^2)"},
		{"sin(x)", "(cos(x)^2)^(1/2)"},
		{"sin(x)", "sqrt((1-sin(x))*(1+sin(x)))"},
		{"x", "sqrt(1-sin(x)^2)/cos(x)"},
		{"x", "cos(x)/sqrt(1-sin(x)^2)"},
		{"log(sin(x))", "sqrt(1-sin(x)^2)/sin(x)"},
		{"sin(x)*sqrt(x)", "sqrt(cos(x)^2)*sqrt(x)+sin(x)/(2*sqrt(x))"},
		{"x", "0/0"},
	} {
		t.Run(tc[0]+" of "+tc[1], func(t *testing.T) {
			if formalGeneratorCertifies(tc[0], tc[1], "x") {
				t.Error("certified")
			}
		})
	}
}
