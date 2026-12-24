package lexer

import (
	"strings"
	"testing"
)

// scanAll returns "TYPE:lexeme" for every token of src up to (excluding) EOF.
func scanAll(src string) []string {
	s := NewScanner(src)
	var out []string
	for {
		tok := s.Next()
		if tok.Type == EOF {
			return out
		}
		out = append(out, tok.Type.String()+":"+tok.Lexeme)
		if len(out) > 64 {
			return out
		}
	}
}

// TestScanner_ImaginarySuffixNeedsIdentifierBoundary pins that the i of "2i" is the
// imaginary unit only when it is not the first letter of a longer identifier
// (Ferratica-qxe4a). Before, "2inf" scanned as IMAG "2i" then IDENT "nf",
// i.e. 2*nf*i.
func TestScanner_ImaginarySuffixNeedsIdentifierBoundary(t *testing.T) {
	cases := []struct {
		src  string
		want []string
	}{
		// Genuine imaginary literals: the next rune is not an identifier rune.
		{"3i", []string{"IMAG:3i"}},
		{"0.1i", []string{"IMAG:0.1i"}},
		{"1.5i", []string{"IMAG:1.5i"}},
		{".5i", []string{"IMAG:.5i"}},
		{"2.25I", []string{"IMAG:2.25I"}},
		{"2i*x", []string{"IMAG:2i", "STAR:*", "IDENT:x"}},
		{"(2i)", []string{"LPAREN:(", "IMAG:2i", "RPAREN:)"}},
		{"2i+1", []string{"IMAG:2i", "PLUS:+", "NUMBER:1"}},
		{"2i-1", []string{"IMAG:2i", "MINUS:-", "NUMBER:1"}},
		{"2i^2", []string{"IMAG:2i", "CARET:^", "NUMBER:2"}},
		{"2i/3", []string{"IMAG:2i", "SLASH:/", "NUMBER:3"}},
		{"2i(x+1)", []string{"IMAG:2i", "LPAREN:(", "IDENT:x", "PLUS:+", "NUMBER:1", "RPAREN:)"}},
		{"f(2i,3)", []string{"IDENT:f", "LPAREN:(", "IMAG:2i", "COMMA:,", "NUMBER:3", "RPAREN:)"}},
		{"2i x", []string{"IMAG:2i", "IDENT:x"}},
		{"2i\n", []string{"IMAG:2i"}},
		// The i continues an identifier: it is NOT consumed, exactly as for "2x".
		{"2in", []string{"NUMBER:2", "IDENT:in"}},
		{"2inf", []string{"NUMBER:2", "IDENT:inf"}},
		{"2Inf", []string{"NUMBER:2", "IDENT:Inf"}},
		{"2ix", []string{"NUMBER:2", "IDENT:ix"}},
		{"2i2", []string{"NUMBER:2", "IDENT:i2"}},
		{"2i_", []string{"NUMBER:2", "IDENT:i_"}},
		{"2i$", []string{"NUMBER:2", "IDENT:i$"}},
		{"2iπ", []string{"NUMBER:2", "IDENT:iπ"}},
		{"0.1in", []string{"NUMBER:0.1", "IDENT:in"}},
		{".5inf", []string{"NUMBER:.5", "IDENT:inf"}},
		{"2x", []string{"NUMBER:2", "IDENT:x"}},
		// Whitespace already separated them before the fix; it must stay that way.
		{"2 in", []string{"NUMBER:2", "IDENT:in"}},
		{"2 inf", []string{"NUMBER:2", "IDENT:inf"}},
		{"2 i", []string{"NUMBER:2", "IDENT:i"}},
		{"2*i", []string{"NUMBER:2", "STAR:*", "IDENT:i"}},
		{"i", []string{"IDENT:i"}},
		// Digits, e and digits without a space between them are one number.
		{"1e5", []string{"NUMBER:1e5"}},
		{"1e-7", []string{"NUMBER:1e-7"}},
		{"2.5e+3", []string{"NUMBER:2.5e+3"}},
		{".5e2", []string{"NUMBER:.5e2"}},
		{"x-1e-7+1", []string{"IDENT:x", "MINUS:-", "NUMBER:1e-7", "PLUS:+", "NUMBER:1"}},
		{"1e-7-2", []string{"NUMBER:1e-7", "MINUS:-", "NUMBER:2"}},
		{"1e5x", []string{"NUMBER:1e5", "IDENT:x"}},
		{"2e3i", []string{"IMAG:2e3i"}},
		{"2e3in", []string{"NUMBER:2e3", "IDENT:in"}},
		// Otherwise the e is a name.
		{"1e", []string{"NUMBER:1", "IDENT:e"}},
		{"2e x", []string{"NUMBER:2", "IDENT:e", "IDENT:x"}},
		{"2ex", []string{"NUMBER:2", "IDENT:ex"}},
		{"2e-x", []string{"NUMBER:2", "IDENT:e", "MINUS:-", "IDENT:x"}},
		{"2e - 7", []string{"NUMBER:2", "IDENT:e", "MINUS:-", "NUMBER:7"}},
		{"2e- 7", []string{"NUMBER:2", "IDENT:e", "MINUS:-", "NUMBER:7"}},
		{"2 e-7", []string{"NUMBER:2", "IDENT:e", "MINUS:-", "NUMBER:7"}},
		{"2*e-7", []string{"NUMBER:2", "STAR:*", "IDENT:e", "MINUS:-", "NUMBER:7"}},
		{"2*e1", []string{"NUMBER:2", "STAR:*", "IDENT:e1"}},
		{"2e1_a", []string{"NUMBER:2", "IDENT:e1_a"}},
		{"2E5", []string{"NUMBER:2", "IDENT:E5"}},
		{"xe5", []string{"IDENT:xe5"}},
		{"x2e5", []string{"IDENT:x2e5"}},
	}
	for _, tc := range cases {
		got := scanAll(tc.src)
		if strings.Join(got, " ") != strings.Join(tc.want, " ") {
			t.Errorf("scan(%q) = %v, want %v", tc.src, got, tc.want)
		}
	}
}
