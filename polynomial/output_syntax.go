package polynomial

import (
	"ferratica/ast"
	"ferratica/lexer"
	"ferratica/parser"
	"fmt"
	"hash/fnv"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

const (
	pngEquationWrapMinLength = 100
	pngEquationWrapMaxChars  = 95
)

// OutputSyntax controls how formatted results are rendered.
type OutputSyntax string

const (
	OutputSyntaxText  OutputSyntax = "text"
	OutputSyntaxLaTeX OutputSyntax = "latex"
	OutputSyntaxPNG   OutputSyntax = "png"
)

// NormalizeOutputSyntax normalizes output syntax values.
func NormalizeOutputSyntax(s OutputSyntax) OutputSyntax {
	switch strings.ToLower(string(s)) {
	case string(OutputSyntaxLaTeX):
		return OutputSyntaxLaTeX
	case string(OutputSyntaxPNG):
		return OutputSyntaxPNG
	default:
		return OutputSyntaxText
	}
}

// ParseOutputSyntax parses user-facing syntax strings.
func ParseOutputSyntax(s string) (OutputSyntax, error) {
	in := strings.TrimSpace(strings.ToLower(s))
	mode := NormalizeOutputSyntax(OutputSyntax(in))
	if mode == OutputSyntaxText && in != "" && in != string(OutputSyntaxText) {
		return "", fmt.Errorf("invalid output syntax %q (want: text, latex, png)", s)
	}
	return mode, nil
}

// RenderIntegrationOutput renders a plain formatted integration string in the
// selected output syntax.
func RenderIntegrationOutput(text string, syntax OutputSyntax) string {
	syntax = NormalizeOutputSyntax(syntax)
	if syntax == OutputSyntaxLaTeX {
		return formatExpressionInlineLaTeX(text)
	}
	return text
}

// RenderIntegrationOutputWithContext renders an integration result with full
// context (integrand and variable). PNG output uses the context to generate a
// suitable filename and write an image file, returning the created path.
func RenderIntegrationOutputWithContext(expr, variable, rendered string, syntax OutputSyntax) (string, error) {
	syntax = NormalizeOutputSyntax(syntax)
	rendered = expandRenderedIntegrationEquivalences(rendered, variable)
	switch syntax {
	case OutputSyntaxLaTeX:
		return formatExpressionInlineLaTeX(rendered), nil
	case OutputSyntaxPNG:
		return renderIntegrationEquationPNG(expr, variable, rendered)
	default:
		return rendered, nil
	}
}

// FormatExpressionInlineLaTeX converts a textual expression into inline LaTeX
// (without surrounding $...$ delimiters).
func FormatExpressionInlineLaTeX(expr string) string {
	return formatExpressionInlineLaTeX(expr)
}

func formatExpressionInlineLaTeX(expr string) string {
	expr = strings.TrimSpace(expr)
	if expr == "" {
		return ""
	}
	if lhs, rhs, ok := splitTopLevelEquality(expr); ok {
		return formatExpressionInlineLaTeX(lhs) + " = " + formatExpressionInlineLaTeX(rhs)
	}
	if matrix, ok := formatMatrixInlineLaTeX(expr); ok {
		return matrix
	}

	placeholderExpr, placeholders := replaceSigmaWithPlaceholders(expr)
	if parsed, errs := parser.Parse(placeholderExpr); len(errs) == 0 && parsed != nil {
		latex := ast.FormatLaTeX(parsed)
		for key, value := range placeholders {
			latex = strings.ReplaceAll(latex, key, value)
		}
		return latex
	}

	// Fallback for parser-incompatible text.
	latex := strings.ReplaceAll(expr, "Σ_{", "\\sum_{")
	latex = typesetConstantIdentifiers(latex)
	latex = strings.ReplaceAll(latex, "*", " \\cdot ")
	return latex
}

// typesetConstantIdentifiers replaces each identifier token of s that names a constant with a LaTeX
// command of its own (ast.LaTeXSymbolName: pi and π give \pi) and keeps every other byte of s, for
// the fallback of formatExpressionInlineLaTeX, which has no syntax tree. The tokens come from the
// engine's lexer, so pi inside a longer identifier (spin, pi2) is untouched, and the rune after a
// replaced pi never continues an identifier, so \pi cannot run into a following letter.
func typesetConstantIdentifiers(s string) string {
	var out strings.Builder
	last := 0
	scanner := lexer.NewScanner(s)
	for tok := scanner.Next(); tok.Type != lexer.EOF; tok = scanner.Next() {
		if tok.Type != lexer.Ident {
			continue
		}
		command := ast.LaTeXSymbolName(tok.Lexeme)
		if command == tok.Lexeme {
			continue
		}
		out.WriteString(s[last:tok.Span.Start.Offset])
		out.WriteString(command)
		last = tok.Span.End.Offset
	}
	if last == 0 {
		return s
	}
	out.WriteString(s[last:])
	return out.String()
}

func formatMatrixInlineLaTeX(expr string) (string, bool) {
	if !strings.HasPrefix(strings.TrimSpace(expr), "[[") {
		return "", false
	}
	matrix, err := parseSymbolicMatrix(expr)
	if err != nil || len(matrix) == 0 {
		return "", false
	}
	rows := make([]string, len(matrix))
	for i, row := range matrix {
		cells := make([]string, len(row))
		for j, cell := range row {
			cells[j] = formatExpressionInlineLaTeX(cell)
		}
		rows[i] = strings.Join(cells, " & ")
	}
	return `\begin{bmatrix}` + strings.Join(rows, ` \\ `) + `\end{bmatrix}`, true
}

func replaceSigmaWithPlaceholders(expr string) (string, map[string]string) {
	placeholders := make(map[string]string)
	var out strings.Builder
	cursor := 0
	count := 0

	for {
		idx := strings.Index(expr[cursor:], "Σ_{")
		if idx < 0 {
			out.WriteString(expr[cursor:])
			break
		}
		idx += cursor
		out.WriteString(expr[cursor:idx])

		sub, term, end, ok := parseSigmaTerm(expr, idx)
		if !ok {
			out.WriteString(expr[idx : idx+len("Σ_{")])
			cursor = idx + len("Σ_{")
			continue
		}

		token := fmt.Sprintf("SIGMA_PLACEHOLDER_%d", count)
		count++
		termLatex := formatExpressionInlineLaTeX(term)
		subLatex := "\\text{" + escapeTextForLaTeX(sub) + "}"
		placeholders[token] = "\\sum_{" + subLatex + "} " + termLatex
		out.WriteString(token)
		cursor = end
	}

	return out.String(), placeholders
}

func parseSigmaTerm(s string, start int) (subscript, term string, end int, ok bool) {
	if start < 0 || start >= len(s) || !strings.HasPrefix(s[start:], "Σ_{") {
		return "", "", 0, false
	}

	i := start + len("Σ_{")
	depth := 1
	subStart := i
	for i < len(s) {
		switch s[i] {
		case '{':
			depth++
		case '}':
			depth--
			if depth == 0 {
				subscript = s[subStart:i]
				i++
				goto SUB_DONE
			}
		}
		i++
	}
	return "", "", 0, false

SUB_DONE:
	for i < len(s) && s[i] == ' ' {
		i++
	}
	termStart := i

	parDepth := 0
	brDepth := 0
	for i < len(s) {
		switch s[i] {
		case '(':
			parDepth++
		case ')':
			if parDepth > 0 {
				parDepth--
			}
		case '{':
			brDepth++
		case '}':
			if brDepth > 0 {
				brDepth--
			}
		}

		if parDepth == 0 && brDepth == 0 && strings.HasPrefix(s[i:], " + ") {
			break
		}
		i++
	}

	term = strings.TrimSpace(s[termStart:i])
	return subscript, term, i, term != ""
}

func escapeTextForLaTeX(s string) string {
	repl := strings.NewReplacer(
		`\\`, `\textbackslash{}`,
		"{", `\{`,
		"}", `\}`,
		"_", `\_`,
		"^", `\textasciicircum{}`,
		"~", `\textasciitilde{}`,
		"#", `\#`,
		"$", `\$`,
		"%", `\%`,
		"&", `\&`,
	)
	return repl.Replace(s)
}

func renderIntegrationEquationPNG(expr, variable, rendered string) (string, error) {
	filePath, err := nextOutputImagePath(expr, variable)
	if err != nil {
		return "", err
	}
	if err := os.MkdirAll(filepath.Dir(filePath), 0o755); err != nil {
		return "", err
	}

	equation := buildDisplayEquationLaTeX(expr, variable, rendered)

	// Use full TeX rendering so PNG output is true math typesetting (fractions,
	// radicals, superscripts, etc.), matching LaTeX-style display expectations.
	tmpDir, err := os.MkdirTemp("", "bl-math-png-*")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(tmpDir)

	texPath := filepath.Join(tmpDir, "equation.tex")
	pdfPath := filepath.Join(tmpDir, "equation.pdf")
	texDoc := fmt.Sprintf(`\documentclass[12pt]{article}
\usepackage{amsmath,amssymb}
\pagestyle{empty}
\begin{document}
\[
\displaystyle %s
\]
\end{document}
`, equation)
	if err := os.WriteFile(texPath, []byte(texDoc), 0o644); err != nil {
		return "", err
	}

	if err := runExternalCommand(tmpDir, "pdflatex", "-interaction=nonstopmode", "-halt-on-error", "equation.tex"); err != nil {
		return "", fmt.Errorf("math png renderer failed at pdflatex stage: %w", err)
	}

	// Try ImageMagick's modern CLI first, then legacy convert.
	magickErr := runExternalCommand("", "magick",
		"-density", "220",
		pdfPath,
		"-background", "white",
		"-alpha", "remove",
		"-alpha", "off",
		"-trim", "+repage",
		filePath,
	)
	if magickErr != nil {
		convertErr := runExternalCommand("", "convert",
			"-density", "220",
			pdfPath,
			"-background", "white",
			"-alpha", "remove",
			"-alpha", "off",
			"-trim", "+repage",
			filePath,
		)
		if convertErr != nil {
			return "", fmt.Errorf("math png renderer failed at image conversion stage (magick: %v; convert: %v)", magickErr, convertErr)
		}
	}

	info, err := os.Stat(filePath)
	if err != nil {
		return "", err
	}
	if info.Size() == 0 {
		return "", fmt.Errorf("math png renderer produced empty output file")
	}
	return filePath, nil
}

func buildDisplayEquationLaTeX(expr, variable, rendered string) string {
	exprLaTeX := formatExpressionInlineLaTeX(strings.TrimSpace(expr))
	varLaTeX := formatExpressionInlineLaTeX(strings.TrimSpace(variable))
	rendered = strings.TrimSpace(rendered)
	resultLaTeX := formatExpressionInlineLaTeX(rendered)
	lhs := fmt.Sprintf(`\int %s\,d%s`, exprLaTeX, varLaTeX)

	if len(rendered) < pngEquationWrapMinLength {
		return fmt.Sprintf(`%s = %s`, lhs, resultLaTeX)
	}

	terms := splitTopLevelSignedTerms(rendered)
	if len(terms) < 3 {
		// Some results are one huge parenthesized sum (e.g. ((...+...))*sqrt(x) + ...).
		// In that case, allow splitting one parenthesis level down.
		terms = splitSignedTermsAtMaxParenDepth(rendered, 1)
	}
	if len(terms) < 3 {
		return fmt.Sprintf(`%s = %s`, lhs, resultLaTeX)
	}

	lines := []string{fmt.Sprintf(`%s &=`, lhs)}
	curr := ""
	for i := 0; i < len(terms); i++ {
		termLatex := formatExpressionInlineLaTeX(terms[i].term)
		segment := termLatex
		switch {
		case i == 0 && terms[i].sign == "-":
			segment = "- " + termLatex
		case i > 0:
			segment = terms[i].sign + " " + termLatex
		}
		if curr == "" {
			curr = segment
			continue
		}
		if len(curr)+1+len(segment) > pngEquationWrapMaxChars {
			lines = append(lines, fmt.Sprintf(`&\quad %s`, curr))
			curr = segment
			continue
		}
		curr += " " + segment
	}
	if curr != "" {
		lines = append(lines, fmt.Sprintf(`&\quad %s`, curr))
	}
	if len(lines) < 2 {
		return fmt.Sprintf(`%s = %s`, lhs, resultLaTeX)
	}

	return `\begin{aligned}` + "\n" + strings.Join(lines, ` \\`+"\n") + "\n" + `\end{aligned}`
}

func expandRenderedIntegrationEquivalences(rendered, variable string) string {
	rendered = strings.TrimSpace(rendered)
	if rendered == "" || strings.Contains(rendered, "=") || !strings.Contains(rendered, "IncompleteBeta(") {
		return rendered
	}
	equiv, ok := buildIncompleteBetaHypergeometricEquivalent(rendered, variable)
	if !ok {
		return rendered
	}
	return rendered + " = " + equiv
}

func buildIncompleteBetaHypergeometricEquivalent(rendered, variable string) (string, bool) {
	parsed, errs := parser.Parse(rendered)
	if len(errs) > 0 || parsed == nil {
		return "", false
	}

	factors := flattenMulFactors(parsed)
	if len(factors) == 0 {
		factors = []ast.Expr{parsed}
	}

	constFactors := make([]ast.Expr, 0, len(factors))
	var betaCall *ast.CallExpr
	for _, factor := range factors {
		call, ok := factor.(*ast.CallExpr)
		if ok && call != nil && call.Callee != nil && len(call.Args) == 3 &&
			strings.EqualFold(strings.TrimSpace(call.Callee.Name), "IncompleteBeta") {
			if betaCall != nil {
				return "", false
			}
			betaCall = call
			continue
		}
		if !isConstantWrtVar(factor, variable) {
			return "", false
		}
		constFactors = append(constFactors, factor)
	}
	if betaCall == nil {
		return "", false
	}

	aArg := betaCall.Args[0]
	bArg := betaCall.Args[1]
	uArg := betaCall.Args[2]
	if aArg == nil || bArg == nil || uArg == nil || !isConstantWrtVar(aArg, variable) || !isConstantWrtVar(bArg, variable) {
		return "", false
	}
	if aConst, ok := evalNumericRationalConstant(aArg); ok && aConst.Sign() == 0 {
		return "", false
	}

	one := ast.NewNumberLiteral(big.NewRat(1, 1))
	equivFactors := append([]ast.Expr{}, constFactors...)
	prefactor := ast.Expr(ast.NewDiv(ast.NewPower(uArg, aArg), aArg))
	if aConst, ok := evalNumericRationalConstant(aArg); ok && aConst.Sign() != 0 {
		prefactor = buildMulFromFactors([]ast.Expr{
			ast.NewNumberLiteral(new(big.Rat).Inv(new(big.Rat).Set(aConst))),
			ast.NewPower(uArg, aArg),
		})
	}
	equivFactors = append(equivFactors,
		prefactor,
		ast.NewCall(
			"Hypergeometric2F1",
			aArg,
			ast.NewSub(one, bArg),
			ast.NewAdd(aArg, one),
			uArg,
		),
	)
	equiv := simplifyOutputAST(buildMulFromFactors(equivFactors), variable)
	if equiv == nil {
		return "", false
	}
	return formatExpr(equiv), true
}

func splitTopLevelEquality(s string) (lhs, rhs string, ok bool) {
	s = strings.TrimSpace(s)
	if s == "" {
		return "", "", false
	}

	depthParen, depthBrace, depthBrack := 0, 0, 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depthParen++
		case ')':
			if depthParen > 0 {
				depthParen--
			}
		case '{':
			depthBrace++
		case '}':
			if depthBrace > 0 {
				depthBrace--
			}
		case '[':
			depthBrack++
		case ']':
			if depthBrack > 0 {
				depthBrack--
			}
		case '=':
			if depthParen == 0 && depthBrace == 0 && depthBrack == 0 {
				lhs = strings.TrimSpace(s[:i])
				rhs = strings.TrimSpace(s[i+1:])
				return lhs, rhs, lhs != "" && rhs != ""
			}
		}
	}
	return "", "", false
}

type signedTerm struct {
	sign string
	term string
}

func splitTopLevelSignedTerms(s string) []signedTerm {
	return splitSignedTermsAtMaxParenDepth(s, 0)
}

func splitSignedTermsAtMaxParenDepth(s string, maxParenDepth int) []signedTerm {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil
	}

	var terms []signedTerm
	depthParen, depthBrace, depthBrack := 0, 0, 0
	start := 0
	sign := "+"

	emit := func(end int) {
		part := strings.TrimSpace(s[start:end])
		if part == "" {
			return
		}
		terms = append(terms, signedTerm{sign: sign, term: part})
	}

	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(':
			depthParen++
		case ')':
			if depthParen > 0 {
				depthParen--
			}
		case '{':
			depthBrace++
		case '}':
			if depthBrace > 0 {
				depthBrace--
			}
		case '[':
			depthBrack++
		case ']':
			if depthBrack > 0 {
				depthBrack--
			}
		}

		if depthBrace != 0 || depthBrack != 0 || depthParen > maxParenDepth {
			continue
		}

		if s[i] != '+' && s[i] != '-' {
			continue
		}
		if i == 0 || i+1 >= len(s) {
			continue
		}
		// Do not split unary signs or exponent/scientific notation signs.
		prev := s[i-1]
		next := s[i+1]
		if prev == '^' || prev == 'e' || prev == 'E' {
			continue
		}
		if strings.ContainsRune("+-*/^([{,", rune(prev)) {
			continue
		}
		if strings.ContainsRune("+-*/^)]},", rune(next)) {
			continue
		}

		emit(i)
		sign = string(s[i])
		start = i + 1
	}

	emit(len(s))
	if len(terms) == 0 {
		return []signedTerm{{sign: "+", term: s}}
	}
	return terms
}

func nextOutputImagePath(expr, variable string) (string, error) {
	dir := strings.TrimSpace(os.Getenv("BL_OUTPUT_IMAGE_DIR"))
	if dir == "" {
		wd, err := os.Getwd()
		if err != nil {
			return "", err
		}
		dir = wd
	}

	exprSlug := sanitizeImageFilenameToken(expr)
	varSlug := sanitizeImageFilenameToken(variable)
	if varSlug == "" {
		varSlug = "x"
	}
	sum := fnv.New64a()
	_, _ = sum.Write([]byte(expr))
	_, _ = sum.Write([]byte("|"))
	_, _ = sum.Write([]byte(variable))
	hash := fmt.Sprintf("%08x", uint32(sum.Sum64()))
	base := fmt.Sprintf("integral_%s_d%s_%s", exprSlug, varSlug, hash)

	path := filepath.Join(dir, base+".png")
	for i := 2; ; i++ {
		if _, err := os.Stat(path); os.IsNotExist(err) {
			abs, absErr := filepath.Abs(path)
			if absErr != nil {
				return path, nil
			}
			return abs, nil
		}
		path = filepath.Join(dir, fmt.Sprintf("%s_%d.png", base, i))
	}
}

func sanitizeImageFilenameToken(s string) string {
	s = strings.ToLower(strings.TrimSpace(s))
	var b strings.Builder
	prevUnderscore := false
	for _, r := range s {
		isAlpha := r >= 'a' && r <= 'z'
		isDigit := r >= '0' && r <= '9'
		if isAlpha || isDigit {
			b.WriteRune(r)
			prevUnderscore = false
			continue
		}
		if !prevUnderscore {
			b.WriteByte('_')
			prevUnderscore = true
		}
	}
	out := strings.Trim(b.String(), "_")
	if out == "" {
		return "expr"
	}
	if len(out) > 48 {
		out = out[:48]
	}
	return out
}

func runExternalCommand(dir string, name string, args ...string) error {
	cmd := exec.Command(name, args...)
	if dir != "" {
		cmd.Dir = dir
	}
	out, err := cmd.CombinedOutput()
	if err != nil {
		details := strings.TrimSpace(string(out))
		if details != "" {
			return fmt.Errorf("%v: %s", err, details)
		}
		return err
	}
	return nil
}
