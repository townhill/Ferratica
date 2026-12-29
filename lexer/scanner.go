package lexer

import (
	"strings"
	"unicode"
	"unicode/utf8"
)

// Scanner produces a stream of tokens from a source string.
type Scanner struct {
	src    string
	offset int
	line   int
	column int
	// program: the signs of the shell's language are read, and are no illegal characters.
	program bool
}

// NewScanner returns a scanner positioned at the beginning of src.
func NewScanner(src string) *Scanner {
	return &Scanner{
		src:    src,
		line:   1,
		column: 1,
	}
}

// NewProgramScanner is NewScanner for a program of the shell, which also has the signs :=, ; and %.
func NewProgramScanner(src string) *Scanner {
	s := NewScanner(src)
	s.program = true
	return s
}

// Next returns the next token from the input, producing EOF when exhausted.
func (s *Scanner) Next() Token {
	s.skipWhitespace()

	startPos := s.position()
	startOffset := s.offset

	r, size, ok := s.peek()
	if !ok {
		return Token{Type: EOF, Span: Span{Start: startPos, End: startPos}}
	}

	// Handle invalid UTF-8 byte sequences eagerly.
	if r == utf8.RuneError && size == 1 {
		s.advance(r, size)
		return s.emit(Illegal, startPos, startOffset)
	}

	switch {
	case isIdentStart(r):
		// Consume the whole identifier.
		//
		// NOTE: The parser supports implicit multiplication (juxtaposition) already,
		// so splitting identifiers into single-letter tokens is unnecessary and can
		// introduce incorrect semantics (e.g. "pi" becomes "p" * "i", where "i" is
		// the imaginary unit; "t1" becomes "t" * 1).
		s.advance(r, size)
		s.scanIdentifierRest()

		return s.emit(Ident, startPos, startOffset)
	case unicode.IsDigit(r):
		s.advance(r, size)
		s.scanNumberRest(false)
		if s.consumeImagUnit() {
			return s.emit(Imag, startPos, startOffset)
		}
		return s.emit(Number, startPos, startOffset)
	}

	s.advance(r, size)

	if s.program {
		if next, n, ok := s.peek(); r == ':' && ok && next == '=' {
			s.advance(next, n)
			return s.emit(Assign, startPos, startOffset)
		}
		switch r {
		case ';':
			return s.emit(Semicolon, startPos, startOffset)
		case '%':
			return s.emit(Percent, startPos, startOffset)
		}
	}

	switch r {
	case '+':
		return s.emit(Plus, startPos, startOffset)
	case '-':
		return s.emit(Minus, startPos, startOffset)
	case '*':
		return s.emit(Star, startPos, startOffset)
	case '/':
		return s.emit(Slash, startPos, startOffset)
	case '^':
		return s.emit(Caret, startPos, startOffset)
	case '(':
		return s.emit(LParen, startPos, startOffset)
	case ')':
		return s.emit(RParen, startPos, startOffset)
	case ',':
		return s.emit(Comma, startPos, startOffset)
	case '[':
		return s.emit(LBracket, startPos, startOffset)
	case ']':
		return s.emit(RBracket, startPos, startOffset)
	case '<', '>', '=', '!':
		return s.scanComparison(r, startPos, startOffset)
	case '≤':
		return s.emit(LessEqual, startPos, startOffset)
	case '≥':
		return s.emit(GreaterEqual, startPos, startOffset)
	case '≠':
		return s.emit(NotEqual, startPos, startOffset)
	case '.':
		// Support leading decimal point numbers like .5.
		if s.scanNumberRest(true) {
			if s.consumeImagUnit() {
				return s.emit(Imag, startPos, startOffset)
			}
			return s.emit(Number, startPos, startOffset)
		}
		return s.emit(Illegal, startPos, startOffset)
	default:
		return s.emit(Illegal, startPos, startOffset)
	}
}

// scanComparison reads the comparison sign that starts with first: < <= > >= = == !=. The sign ==
// is another spelling of =. A "!" that no "=" follows is the sign of the factorial, so "n!=5" reads n != 5,
// and "n! = 5" is an equation.
func (s *Scanner) scanComparison(first rune, startPos Position, startOffset int) Token {
	withEqual := false
	if r, size, ok := s.peek(); ok && r == '=' {
		s.advance(r, size)
		withEqual = true
	}
	typ := Illegal
	switch {
	case first == '=':
		typ = Equal
	case first == '!' && withEqual:
		typ = NotEqual
	case first == '!':
		typ = Bang
	case first == '<' && withEqual:
		typ = LessEqual
	case first == '<':
		typ = Less
	case first == '>' && withEqual:
		typ = GreaterEqual
	case first == '>':
		typ = Greater
	}
	return s.emit(typ, startPos, startOffset)
}

func (s *Scanner) skipWhitespace() {
	for {
		r, size, ok := s.peek()
		if !ok {
			return
		}
		if !unicode.IsSpace(r) {
			return
		}
		s.advance(r, size)
	}
}

func (s *Scanner) scanIdentifierRest() {
	for {
		r, size, ok := s.peek()
		if !ok || !isIdentPart(r) {
			return
		}
		s.advance(r, size)
	}
}

// scanNumberRest consumes the rest of a number: its digits, the fractional part and the exponent (scanExponent).
// If leadingDot is true, the caller already consumed an initial dot.
func (s *Scanner) scanNumberRest(leadingDot bool) bool {
	seenDot := leadingDot
	sawDigit := false
	for {
		r, size, ok := s.peek()
		if !ok {
			break
		}
		switch {
		case unicode.IsDigit(r):
			sawDigit = true
			s.advance(r, size)
		case r == '.' && !seenDot:
			seenDot = true
			s.advance(r, size)
		default:
			goto done
		}
	}

done:
	if !sawDigit && leadingDot {
		return false
	}
	s.scanExponent()
	return true
}

// scanExponent consumes the exponent of a number: e, a sign or none, and digits, with no space between them. So
// 1e-7, 2.5e3 and .5e+2 are numbers, and "1e5x" is 1e5*x as "2x" is 2*x. Without digits the e is Euler's
// number: "2e", "2e x", "2e-x" and "2e - 7" hold 2*e. A name that goes on with _ or $ after the digits, as in
// "2e1_a", stays a name, and so does a capital E.
func (s *Scanner) scanExponent() {
	rest := s.src[s.offset:]
	if !strings.HasPrefix(rest, "e") {
		return
	}
	n := 1
	if n < len(rest) && (rest[n] == '+' || rest[n] == '-') {
		n++
	}
	digits := n
	for n < len(rest) && '0' <= rest[n] && rest[n] <= '9' {
		n++
	}
	if n == digits || n < len(rest) && (rest[n] == '_' || rest[n] == '$') {
		return
	}
	for _, r := range rest[:n] {
		s.advance(r, 1)
	}
}

// consumeImagUnit consumes an imaginary-unit suffix (i or I) directly after a
// number, but only when that i is a token of its own: the rune after it must not
// continue an identifier (letter, digit, underscore or $). So "2i", "2i*x",
// "2i)" and "2i+1" are imaginary literals, while "2in" and "2inf" are the number
// 2 followed by the identifiers "in" and "inf" (implicit multiplication, exactly
// as "2x" is). Swallowing the i of "inf" turned 2inf into 2*nf*i
// (Ferratica-qxe4a).
func (s *Scanner) consumeImagUnit() bool {
	r, size, ok := s.peek()
	if !ok {
		return false
	}
	if r != 'i' && r != 'I' {
		return false
	}
	if after := s.offset + size; after < len(s.src) {
		next, _ := utf8.DecodeRuneInString(s.src[after:])
		if isIdentPart(next) {
			return false
		}
	}
	s.advance(r, size)
	return true
}

func (s *Scanner) emit(typ Type, start Position, startOffset int) Token {
	end := s.position()
	return Token{
		Type:   typ,
		Lexeme: s.src[startOffset:s.offset],
		Span: Span{
			Start: start,
			End:   end,
		},
	}
}

func (s *Scanner) position() Position {
	return Position{
		Offset: s.offset,
		Line:   s.line,
		Column: s.column,
	}
}

func (s *Scanner) peek() (rune, int, bool) {
	if s.offset >= len(s.src) {
		return 0, 0, false
	}
	r, size := utf8.DecodeRuneInString(s.src[s.offset:])
	return r, size, true
}

func (s *Scanner) advance(r rune, size int) {
	s.offset += size
	if r == '\n' {
		s.line++
		s.column = 1
		return
	}
	if r == '\r' {
		s.line++
		s.column = 1
		return
	}
	s.column++
}

func isIdentStart(r rune) bool {
	return r == '_' || r == '$' || unicode.IsLetter(r)
}

func isIdentPart(r rune) bool {
	return isIdentStart(r) || unicode.IsDigit(r)
}
