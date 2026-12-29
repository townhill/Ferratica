package cmd

func init() {
	entries := []replCommandHelpEntry{
		{
			Name:        "dsolve",
			Usage:       "dsolve(ode, y, x)",
			Description: "Classify and solve supported symbolic ODE families",
			Theory:      "Recognizes first-order linear, separable, exact, Bernoulli, homogeneous first-order forms, plus constant-coefficient linear equations of any order whose characteristic polynomial factors over the rationals into factors of degree at most four (exact roots, undetermined coefficients, variation of parameters), and Euler-Cauchy equations of any order. Derivatives are written y', y'(x) or diff(y(x), x); an equation with y at another argument, such as y(x - 1), is unsupported. Unsupported families return an explicit classification instead of a fake closed form.",
			Example:     "dsolve(diff(y(x), x) + y(x) = x, y, x)",
			Output:      "general_solution = y = (C1 + (x - 1)*exp(x)) / exp(x)",
			Topic:       "calculus",
		},
		{
			Name:        "rsolve",
			Usage:       "rsolve(equation, a, n[, a(0) = c, ...])",
			Description: "Solve a linear recurrence with polynomial coefficients",
			Theory:      "First-order equations by a product and a sum, constant coefficients by the characteristic polynomial, whose roots of degree three or more are RootOf numbers, and higher orders with polynomial coefficients by Petkovsek's algorithm Hyper. Without initial values the solution has the constants C1, C2, ....",
			Example:     "rsolve(a(n+1) = 2*a(n) + 1, a, n, a(0) = 0)",
			Output:      "2^n-1",
			Topic:       "calculus",
		},
		{
			Name:        "ode_classify",
			Usage:       "ode_classify(ode, y, x)",
			Description: "Classify supported symbolic ODE families without solving",
			Theory:      "Runs the same conservative classifier as dsolve, reporting order, linearity, normal form, and fallback status.",
			Example:     "ode_classify(diff(y(x), x, 2) + y(x), y, x)",
			Output:      "type = constant_coefficient_linear",
			Topic:       "calculus",
		},
		{
			Name:        "special_ode_family",
			Usage:       "special_ode_family(name)",
			Description: "Advanced special ODE family metadata",
			Theory:      "Returns NIST-backed canonical forms, parameter caveats, and solution notation for Mathieu, modified Mathieu, Hill, spheroidal, Heun, and confluent Heun equations.",
			Example:     "special_ode_family(mathieu)",
			Output:      "w'' + (a - 2*q*cos(2*z))*w = 0",
			Topic:       "calculus",
		},
	}
	for _, entry := range entries {
		replCommandHelpRegistry[entry.Name] = entry
		replStandaloneCommands[entry.Name] = true
		replCommandTopics[entry.Name] = entry.Topic
	}
}
