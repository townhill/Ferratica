package polynomial

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"
)

var recurringDecimalPattern = regexp.MustCompile(`^\s*([+-]?)(\d+)(?:\.(\d*?)(?:\((\d+)\))?)?\s*$`)

// Keep REPL-facing decimal renderings bounded while preserving exact cycle metadata.
const maxRenderedDecimalDigits = 512

// FractionToDecimalString converts a rational number to a recurring-decimal
// representation together with exact preperiod/period metadata.
func FractionToDecimalString(aExpr, bExpr string) (string, error) {
	num, den, err := parseRationalPair(aExpr, bExpr, "fraction_to_decimal")
	if err != nil {
		return "", err
	}
	meta, err := rationalDecimalMetadata(num, den)
	if err != nil {
		return "", err
	}
	return meta.formatted(), nil
}

// DecimalPeriodString returns the repetend length of a/b in base 10 after
// reduction. Terminating decimals have period 0.
func DecimalPeriodString(aExpr, bExpr string) (string, error) {
	num, den, err := parseRationalPair(aExpr, bExpr, "decimal_period")
	if err != nil {
		return "", err
	}
	meta, err := rationalDecimalMetadata(num, den)
	if err != nil {
		return "", err
	}
	return meta.period.String(), nil
}

// RepetendLengthString is an alias for DecimalPeriodString.
func RepetendLengthString(aExpr, bExpr string) (string, error) {
	return DecimalPeriodString(aExpr, bExpr)
}

// DecimalToFractionString parses a terminating or recurring decimal such as
// 0.28(145) and returns the exact reduced fraction.
func DecimalToFractionString(decimalRaw string) (string, error) {
	rat, err := parseRecurringDecimalToRat(decimalRaw)
	if err != nil {
		return "", err
	}
	return rat.RatString(), nil
}

type rationalDecimalMeta struct {
	expansion        string
	expansionOmitted bool
	reducedNum       *big.Int
	reducedDen       *big.Int
	terminates       bool
	preperiod        int
	period           *big.Int
	twoExp           int
	fiveExp          int
	tail             *big.Int
}

func (m rationalDecimalMeta) formatted() string {
	expansion := m.expansion
	if m.expansionOmitted {
		totalDigits := new(big.Int).Add(big.NewInt(int64(m.preperiod)), m.period)
		expansion = fmt.Sprintf("decimal expansion omitted (preperiod + period = %s exceeds %d digits)", totalDigits.String(), maxRenderedDecimalDigits)
	}
	return fmt.Sprintf("%s [reduced=%s/%s, terminating=%t, preperiod=%d, period=%s, split=2^%d * 5^%d * %s]",
		expansion, m.reducedNum.String(), m.reducedDen.String(), m.terminates, m.preperiod, m.period.String(), m.twoExp, m.fiveExp, m.tail.String())
}

func parseRationalPair(aExpr, bExpr, name string) (*big.Int, *big.Int, error) {
	num, err := parseIntBigExpr(aExpr, name+" numerator")
	if err != nil {
		return nil, nil, err
	}
	den, err := parseIntBigExpr(bExpr, name+" denominator")
	if err != nil {
		return nil, nil, err
	}
	if den.Sign() == 0 {
		return nil, nil, fmt.Errorf("%s denominator must be nonzero", name)
	}
	return num, den, nil
}

func rationalDecimalMetadata(num, den *big.Int) (rationalDecimalMeta, error) {
	reducedNum, reducedDen := reduceSignedFraction(num, den)
	twoExp, fiveExp, tail := splitDecimalDenominator(reducedDen)
	preperiod := maxDecimalInt(twoExp, fiveExp)
	period := big.NewInt(0)
	if tail.Cmp(big.NewInt(1)) != 0 {
		order, ok, err := multiplicativeOrderBig(big.NewInt(10), tail)
		if err != nil {
			return rationalDecimalMeta{}, err
		}
		if !ok {
			return rationalDecimalMeta{}, fmt.Errorf("decimal period is undefined because gcd(10, %s) != 1 after removing 2 and 5 factors", tail.String())
		}
		period = new(big.Int).Set(order)
	}
	expansionOmitted := !shouldRenderDecimalExpansion(preperiod, period)
	expansion := ""
	if !expansionOmitted {
		expansion = recurringDecimalExpansion(reducedNum, reducedDen)
	}
	return rationalDecimalMeta{
		expansion:        expansion,
		expansionOmitted: expansionOmitted,
		reducedNum:       reducedNum,
		reducedDen:       reducedDen,
		terminates:       tail.Cmp(big.NewInt(1)) == 0,
		preperiod:        preperiod,
		period:           period,
		twoExp:           twoExp,
		fiveExp:          fiveExp,
		tail:             tail,
	}, nil
}

func recurringDecimalExpansion(num, den *big.Int) string {
	if den.Sign() == 0 {
		return "undefined"
	}
	sign := ""
	numer := new(big.Int).Set(num)
	denom := new(big.Int).Set(den)
	if numer.Sign() < 0 {
		sign = "-"
		numer.Abs(numer)
	}
	if denom.Sign() < 0 {
		if sign == "" {
			sign = "-"
		} else {
			sign = ""
		}
		denom.Abs(denom)
	}

	intPart := new(big.Int).Quo(numer, denom)
	remainder := new(big.Int).Mod(numer, denom)
	if remainder.Sign() == 0 {
		return sign + intPart.String()
	}

	digits := make([]byte, 0)
	seen := make(map[string]int)
	repeatStart := -1
	for remainder.Sign() != 0 {
		key := remainder.String()
		if pos, ok := seen[key]; ok {
			repeatStart = pos
			break
		}
		seen[key] = len(digits)
		remainder.Mul(remainder, big.NewInt(10))
		digit := new(big.Int).Quo(remainder, denom)
		remainder.Mod(remainder, denom)
		digits = append(digits, byte('0'+digit.Int64()))
	}
	if repeatStart < 0 {
		return sign + intPart.String() + "." + string(digits)
	}
	return sign + intPart.String() + "." + string(digits[:repeatStart]) + "(" + string(digits[repeatStart:]) + ")"
}

func reduceSignedFraction(num, den *big.Int) (*big.Int, *big.Int) {
	n := new(big.Int).Set(num)
	d := new(big.Int).Set(den)
	if d.Sign() < 0 {
		n.Neg(n)
		d.Neg(d)
	}
	g := new(big.Int).GCD(nil, nil, new(big.Int).Abs(n), d)
	if g.Sign() > 0 {
		n.Quo(n, g)
		d.Quo(d, g)
	}
	return n, d
}

func splitDecimalDenominator(den *big.Int) (int, int, *big.Int) {
	work := new(big.Int).Set(den)
	twoExp := 0
	fiveExp := 0
	zero := big.NewInt(0)
	for new(big.Int).Mod(work, big.NewInt(2)).Cmp(zero) == 0 {
		work.Quo(work, big.NewInt(2))
		twoExp++
	}
	for new(big.Int).Mod(work, big.NewInt(5)).Cmp(zero) == 0 {
		work.Quo(work, big.NewInt(5))
		fiveExp++
	}
	return twoExp, fiveExp, work
}

func parseRecurringDecimalToRat(raw string) (*big.Rat, error) {
	match := recurringDecimalPattern.FindStringSubmatch(strings.TrimSpace(raw))
	if match == nil {
		return nil, fmt.Errorf("decimal_to_fraction expects syntax like 0.125, 0.(3), or 0.28(145)")
	}
	signText := match[1]
	intPartText := match[2]
	nonRepeatText := match[3]
	repeatText := match[4]

	intPart := new(big.Int)
	if _, ok := intPart.SetString(intPartText, 10); !ok {
		return nil, fmt.Errorf("invalid integer part in recurring decimal")
	}

	result := new(big.Rat).SetInt(intPart)
	if nonRepeatText != "" {
		scale := pow10Big(len(nonRepeatText))
		nonRepeat := new(big.Int)
		if _, ok := nonRepeat.SetString(nonRepeatText, 10); !ok {
			return nil, fmt.Errorf("invalid non-repeating decimal block")
		}
		result.Add(result, new(big.Rat).SetFrac(nonRepeat, scale))
	}
	if repeatText != "" {
		repeat := new(big.Int)
		if _, ok := repeat.SetString(repeatText, 10); !ok {
			return nil, fmt.Errorf("invalid repeating decimal block")
		}
		scale := pow10Big(len(nonRepeatText))
		repScale := new(big.Int).Sub(pow10Big(len(repeatText)), big.NewInt(1))
		den := new(big.Int).Mul(scale, repScale)
		result.Add(result, new(big.Rat).SetFrac(repeat, den))
	}
	if signText == "-" {
		result.Neg(result)
	}
	return result, nil
}

func pow10Big(exp int) *big.Int {
	if exp <= 0 {
		return big.NewInt(1)
	}
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(exp)), nil)
}

func maxDecimalInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}

func shouldRenderDecimalExpansion(preperiod int, period *big.Int) bool {
	totalDigits := new(big.Int).Add(big.NewInt(int64(preperiod)), period)
	return totalDigits.Cmp(big.NewInt(maxRenderedDecimalDigits)) <= 0
}
