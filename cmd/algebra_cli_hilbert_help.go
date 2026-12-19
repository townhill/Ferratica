package cmd

import "strings"

// hilbertHelpIntro is the description in `ferratica hilbert --help`, before the examples.
const hilbertHelpIntro = `H f(x) = (1/pi) PV of the integral of f(t)/(t - x) over the real line (Debnath-Bhatta
(9.2.1), Erdelyi Tables of Integral Transforms Vol. II p.239, NIST 1.14.41), so that
H cos(a*t) = -sin(a*x); Poularikas's handbook uses the opposite sign. f must be rational in t,
vanish at infinity (numerator degree below denominator degree) and have no pole on the real
line. Its coefficients may contain i and symbolic parameters. Each pole's half-plane is decided
exactly. With parameters, which are complex, the half-plane is stated as sgn(re(...)) or
sgn(im(...)), and the answer holds wherever those arguments are nonzero and the expression is
defined (where two poles merge it is the limit). sqrt is the principal square root. Anything
else, such as a real pole, a polynomial part, or a factor irreducible over Q(i) of degree above
2 with roots on both sides, is declined with status "unsupported"; the result is never an
unevaluated transform. The REPL has the same command as hilbert(expr[, t[, x]]).`

// hilbertHelpExample is one example in the hilbert help: the expression, run as
// ferratica hilbert "<expr>" t x, and the exact text the command prints for it.
type hilbertHelpExample struct {
	note, expr, output string
}

// hilbertHelpExamples is the single source of the examples in the hilbert help and in the
// manual's Hilbert section. TestHilbertHelpExamplesRun runs each one and compares what it
// prints with output, and checks that the manual shows the same command and output.
var hilbertHelpExamples = []hilbertHelpExample{
	{"Debnath-Bhatta (9.2.10): for Re a > 0 this is a/(x^2 + a^2)",
		"t/(t^2+a^2)", "a*sgn(re(a))/(x^2 + a^2)"},
	{"poles at i and -i, one in each half-plane",
		"1/(t^2+1)", "-x/(x^2 + 1)"},
	{"a repeated pole",
		"1/(t^2+1)^2", "-(x^3 + 3*x)/(2*(x^2 + 1)^2)"},
	{"a parameter: the pole t = a is in the upper half-plane when im(a) > 0",
		"1/(t-a)", "-i*sgn(im(a))/(x - a)"},
	{"t^4 + 1 = (t^2 - i)(t^2 + i), and each factor has a root in each half-plane",
		"1/(1+t^4)", "-sqrt(2)*(x^3 + x)/(2*(x^4 + 1))"},
	{"declined: a pole on the real line",
		"1/(t-1)", "unsupported: the function has a pole on the real line (a root of t - 1): its Hilbert transform is not a classical principal value"},
}

// command is the shell command of the example.
func (e hilbertHelpExample) command() string {
	return `ferratica hilbert "` + e.expr + `" t x`
}

// hilbertLongHelp is the description and the examples, each a comment, the command and, on the
// next line, what it prints.
func hilbertLongHelp() string {
	var b strings.Builder
	b.WriteString(hilbertHelpIntro)
	b.WriteString("\n\nExamples (each command, then what it prints):")
	for _, e := range hilbertHelpExamples {
		b.WriteString("\n  # " + e.note)
		b.WriteString("\n  " + e.command())
		b.WriteString("\n  " + e.output)
	}
	return b.String()
}
