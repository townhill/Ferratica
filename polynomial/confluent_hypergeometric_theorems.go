package polynomial

import (
	"ferratica/ast"
	"fmt"
	"strings"
)

type slaterTheoremEntry struct {
	Key     string
	Formula string
}

func normalizeSlaterTheoremArg(raw string) (string, error) {
	parsed, err := parseStandaloneExpr(raw)
	if err != nil {
		return "", err
	}
	return ast.Format(parsed), nil
}

func formatSlaterTheoremBundle(entries []slaterTheoremEntry) string {
	parts := make([]string, 0, len(entries))
	for _, entry := range entries {
		parts = append(parts, entry.Key+" = "+entry.Formula)
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func sumInf(body string) string {
	return "Sum(n=0..inf, " + body + ")"
}

func KummerRecurrencesString(aRaw, bRaw, xRaw string) (string, error) {
	a, err := normalizeSlaterTheoremArg(aRaw)
	if err != nil {
		return "", err
	}
	b, err := normalizeSlaterTheoremArg(bRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_2_1", fmt.Sprintf("(%s-%s)*Hypergeometric1F1(%s-1,%s,%s) + (2*(%s)-%s+%s)*Hypergeometric1F1(%s,%s,%s) - (%s)*Hypergeometric1F1(%s+1,%s,%s) = 0", b, a, a, b, x, a, b, x, a, b, x, a, a, b, x)},
		{"eq_2_2_2", fmt.Sprintf("(%s)*(%s-1)*Hypergeometric1F1(%s,%s-1,%s) - (%s)*(%s-1+%s)*Hypergeometric1F1(%s,%s,%s) + (%s-%s)*%s*Hypergeometric1F1(%s,%s+1,%s) = 0", b, b, a, b, x, b, b, x, a, b, x, b, a, x, a, b, x)},
		{"eq_2_2_3", fmt.Sprintf("(1+%s-%s)*Hypergeometric1F1(%s,%s,%s) - (%s)*Hypergeometric1F1(%s+1,%s,%s) + (%s-1)*Hypergeometric1F1(%s,%s-1,%s) = 0", a, b, a, b, x, a, a, b, x, b, a, b, x)},
		{"eq_2_2_4", fmt.Sprintf("(%s)*Hypergeometric1F1(%s,%s,%s) - (%s)*Hypergeometric1F1(%s-1,%s,%s) - %s*Hypergeometric1F1(%s,%s+1,%s) = 0", b, a, b, x, b, a, b, x, x, a, b, x)},
		{"eq_2_2_5", fmt.Sprintf("(%s)*(%s+%s)*Hypergeometric1F1(%s,%s,%s) - (%s-%s)*%s*Hypergeometric1F1(%s,%s+1,%s) - (%s)*(%s)*Hypergeometric1F1(%s+1,%s,%s) = 0", b, a, x, a, b, x, b, a, x, a, b, x, a, b, a, b, x)},
		{"eq_2_2_6", fmt.Sprintf("(%s-1+%s)*Hypergeometric1F1(%s,%s,%s) + (%s-%s)*Hypergeometric1F1(%s-1,%s,%s) - (%s-1)*Hypergeometric1F1(%s,%s-1,%s) = 0", a, x, a, b, x, b, a, a, b, x, b, a, b, x)},
	}), nil
}

func TricomiRecurrencesString(aRaw, bRaw, xRaw string) (string, error) {
	a, err := normalizeSlaterTheoremArg(aRaw)
	if err != nil {
		return "", err
	}
	b, err := normalizeSlaterTheoremArg(bRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_2_8", fmt.Sprintf("HypergeometricU(%s-1,%s,%s) - (2*(%s)-%s+%s)*HypergeometricU(%s,%s,%s) + (%s)*(1+%s-%s)*HypergeometricU(%s+1,%s,%s) = 0", a, b, x, a, b, x, a, b, x, a, a, b, a, b, x)},
		{"eq_2_2_9", fmt.Sprintf("(%s-%s-1)*HypergeometricU(%s,%s-1,%s) - (%s+%s-1)*HypergeometricU(%s,%s,%s) + %s*HypergeometricU(%s,%s+1,%s) = 0", b, a, a, b, x, b, x, a, b, x, x, a, b, x)},
		{"eq_2_2_10", fmt.Sprintf("HypergeometricU(%s,%s,%s) - (%s)*HypergeometricU(%s+1,%s,%s) - HypergeometricU(%s,%s-1,%s) = 0", a, b, x, a, a, b, x, a, b, x)},
		{"eq_2_2_11", fmt.Sprintf("(%s-%s)*HypergeometricU(%s,%s,%s) + HypergeometricU(%s-1,%s,%s) - %s*HypergeometricU(%s,%s+1,%s) = 0", b, a, a, b, x, a, b, x, x, a, b, x)},
		{"eq_2_2_12", fmt.Sprintf("(%s+%s)*HypergeometricU(%s,%s,%s) - %s*HypergeometricU(%s,%s+1,%s) + (%s)*(%s-%s-1)*HypergeometricU(%s+1,%s,%s) = 0", a, x, a, b, x, x, a, b, x, a, b, a, a, b, x)},
		{"eq_2_2_13", fmt.Sprintf("(%s+%s-1)*HypergeometricU(%s,%s,%s) - HypergeometricU(%s-1,%s,%s) + (1+%s-%s)*HypergeometricU(%s,%s-1,%s) = 0", a, x, a, b, x, a, b, x, a, b, a, b, x)},
	}), nil
}

func KummerAdditionString(aRaw, bRaw, xRaw, yRaw string) (string, error) {
	a, err := normalizeSlaterTheoremArg(aRaw)
	if err != nil {
		return "", err
	}
	b, err := normalizeSlaterTheoremArg(bRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_3_2", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s+%s) = %s", a, b, x, y, sumInf(fmt.Sprintf("(%s)_n*%s^n/((%s)_n*n!)*Hypergeometric1F1(%s+n,%s+n,%s)", a, y, b, a, b, x)))},
		{"eq_2_3_3", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s+%s) = ((%s+%s)/%s)^(1-%s) * %s", a, b, x, y, x, y, x, b, sumInf(fmt.Sprintf("(1-%s)_n*(-%s)^n/(n!*%s^n)*Hypergeometric1F1(%s,%s-n,%s)", b, y, x, a, b, x)))},
		{"eq_2_3_4", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s+%s) = (%s/(%s+%s))^(%s) * %s", a, b, x, y, x, x, y, a, sumInf(fmt.Sprintf("(%s)_n*%s^n/(n!*(%s+%s)^n)*Hypergeometric1F1(%s+n,%s,%s)", a, y, x, y, a, b, x)))},
		{"eq_2_3_5", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s+%s) = exp(%s) * %s", a, b, x, y, y, sumInf(fmt.Sprintf("(%s-%s)_n*(-%s)^n/((%s)_n*n!)*Hypergeometric1F1(%s,%s+n,%s)", b, a, y, b, a, b, x)))},
		{"eq_2_3_6", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s+%s) = exp(%s) * (%s/(%s+%s))^(%s-%s) * %s", a, b, x, y, y, x, x, y, b, a, sumInf(fmt.Sprintf("(%s-%s)_n*(%s)^n/((%s+%s)^n*n!)*Hypergeometric1F1(%s-n,%s,%s)", b, a, y, x, y, a, b, x)))},
		{"eq_2_3_7", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s+%s) = exp(%s) * ((%s+%s)/%s)^(1-%s) * %s", a, b, x, y, y, x, y, x, b, sumInf(fmt.Sprintf("(1-%s)_n*(-%s)^n/(n!*%s^n)*Hypergeometric1F1(%s-n,%s-n,%s)", b, y, x, a, b, x)))},
	}), nil
}

func TricomiAdditionString(aRaw, bRaw, xRaw, yRaw string) (string, error) {
	a, err := normalizeSlaterTheoremArg(aRaw)
	if err != nil {
		return "", err
	}
	b, err := normalizeSlaterTheoremArg(bRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_3_8", fmt.Sprintf("HypergeometricU(%s,%s,%s+%s) = %s", a, b, x, y, sumInf(fmt.Sprintf("(-1)^n*(%s)_n*%s^n/n!*HypergeometricU(%s+n,%s+n,%s)", a, y, a, b, x)))},
		{"eq_2_3_9", fmt.Sprintf("HypergeometricU(%s,%s,%s+%s) = (%s/(%s+%s))^(%s) * %s", a, b, x, y, x, x, y, a, sumInf(fmt.Sprintf("(%s)_n*(1+%s-%s)_n/n!*(%s/(%s+%s))^n*HypergeometricU(%s+n,%s,%s)", a, a, b, y, x, y, a, b, x)))},
		{"eq_2_3_10", fmt.Sprintf("HypergeometricU(%s,%s,%s+%s) = (%s/(%s+%s))^(%s-1) * %s", a, b, x, y, x, x, y, b, sumInf(fmt.Sprintf("(1+%s-%s)_n*(-%s)^n/(n!*%s^n)*HypergeometricU(%s,%s-n,%s)", a, b, y, x, a, b, x)))},
		{"eq_2_3_11", fmt.Sprintf("HypergeometricU(%s,%s,%s+%s) = exp(%s) * %s", a, b, x, y, y, sumInf(fmt.Sprintf("(-1)^n*%s^n/n!*HypergeometricU(%s,%s+n,%s)", y, a, b, x)))},
		{"eq_2_3_12", fmt.Sprintf("HypergeometricU(%s,%s,%s+%s) = exp(%s) * (%s/(%s+%s))^(%s-%s) * %s", a, b, x, y, y, x, x, y, b, a, sumInf(fmt.Sprintf("(-1)^n*%s^n/(n!*(%s+%s)^n)*HypergeometricU(%s-n,%s,%s)", y, x, y, a, b, x)))},
		{"eq_2_3_13", fmt.Sprintf("HypergeometricU(%s,%s,%s+%s) = exp(%s) * (%s/(%s+%s))^(%s-1) * %s", a, b, x, y, y, x, x, y, b, sumInf(fmt.Sprintf("(-1)^n*%s^n/(n!*%s^n)*HypergeometricU(%s-n,%s-n,%s)", y, x, a, b, x)))},
	}), nil
}

func KummerMultiplicationString(aRaw, bRaw, xRaw, yRaw string) (string, error) {
	a, err := normalizeSlaterTheoremArg(aRaw)
	if err != nil {
		return "", err
	}
	b, err := normalizeSlaterTheoremArg(bRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_3_15", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s*%s) = %s", a, b, x, y, sumInf(fmt.Sprintf("(%s)_n*%s^n*(%s-1)^n/((%s)_n*n!)*Hypergeometric1F1(%s+n,%s+n,%s)", a, x, y, b, a, b, x)))},
		{"eq_2_3_16", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s*%s) = %s^(1-%s) * %s", a, b, x, y, y, b, sumInf(fmt.Sprintf("(1-%s)_n*(1-%s)^n/n!*Hypergeometric1F1(%s,%s-n,%s)", b, y, a, b, x)))},
		{"eq_2_3_17", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s*%s) = %s^(-%s) * %s", a, b, x, y, y, a, sumInf(fmt.Sprintf("(%s)_n*(%s-1)^n/(n!*%s^n)*Hypergeometric1F1(%s+n,%s,%s)", a, y, y, a, b, x)))},
		{"eq_2_3_18", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s*%s) = exp((%s-1)*%s) * %s", a, b, x, y, y, x, sumInf(fmt.Sprintf("(%s-%s)_n*(1-%s)^n*%s^n/((%s)_n*n!)*Hypergeometric1F1(%s,%s+n,%s)", b, a, y, x, b, a, b, x)))},
		{"eq_2_3_19", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s*%s) = exp((%s-1)*%s) * %s^(1-%s) * %s", a, b, x, y, y, x, y, b, sumInf(fmt.Sprintf("(1-%s)_n*(1-%s)^n/n!*Hypergeometric1F1(%s-n,%s-n,%s)", b, y, a, b, x)))},
		{"eq_2_3_20", fmt.Sprintf("Hypergeometric1F1(%s,%s,%s*%s) = exp((%s-1)*%s) * %s^(%s-%s) * %s", a, b, x, y, y, x, y, a, b, sumInf(fmt.Sprintf("(%s-%s)_n*(%s-1)^n/(n!*%s^n)*Hypergeometric1F1(%s-n,%s,%s)", b, a, y, y, a, b, x)))},
	}), nil
}

func TricomiMultiplicationString(aRaw, bRaw, xRaw, yRaw string) (string, error) {
	a, err := normalizeSlaterTheoremArg(aRaw)
	if err != nil {
		return "", err
	}
	b, err := normalizeSlaterTheoremArg(bRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_3_21", fmt.Sprintf("HypergeometricU(%s,%s,%s*%s) = %s", a, b, x, y, sumInf(fmt.Sprintf("(%s)_n*(1-%s)^n*%s^n/n!*HypergeometricU(%s+n,%s+n,%s)", a, y, x, a, b, x)))},
		{"eq_2_3_22", fmt.Sprintf("HypergeometricU(%s,%s,%s*%s) = %s^(-%s) * %s", a, b, x, y, y, a, sumInf(fmt.Sprintf("(%s)_n*(1+%s-%s)_n*(%s-1)^n/(n!*%s^n)*HypergeometricU(%s+n,%s,%s)", a, a, b, y, y, a, b, x)))},
		{"eq_2_3_23", fmt.Sprintf("HypergeometricU(%s,%s,%s*%s) = %s^(1-%s) * %s", a, b, x, y, y, b, sumInf(fmt.Sprintf("(1+%s-%s)_n*(1-%s)^n/n!*HypergeometricU(%s,%s-n,%s)", a, b, y, a, b, x)))},
		{"eq_2_3_24", fmt.Sprintf("HypergeometricU(%s,%s,%s*%s) = exp((%s-1)*%s) * %s", a, b, x, y, y, x, sumInf(fmt.Sprintf("(1-%s)^n*%s^n/n!*HypergeometricU(%s,%s+n,%s)", y, x, a, b, x)))},
		{"eq_2_3_25", fmt.Sprintf("HypergeometricU(%s,%s,%s*%s) = exp((%s-1)*%s) * %s^(%s-%s) * %s", a, b, x, y, y, x, y, a, b, sumInf(fmt.Sprintf("(1-%s)^n/(n!*%s^n)*HypergeometricU(%s-n,%s,%s)", y, y, a, b, x)))},
		{"eq_2_3_26", fmt.Sprintf("HypergeometricU(%s,%s,%s*%s) = exp((%s-1)*%s) * %s^(1-%s) * %s", a, b, x, y, y, x, y, b, sumInf(fmt.Sprintf("(1-%s)^n/n!*HypergeometricU(%s-n,%s-n,%s)", y, a, b, x)))},
	}), nil
}

func WhittakerMRecurrencesString(kRaw, mRaw, xRaw string) (string, error) {
	k, err := normalizeSlaterTheoremArg(kRaw)
	if err != nil {
		return "", err
	}
	m, err := normalizeSlaterTheoremArg(mRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_5_1", fmt.Sprintf("(2*%s)/sqrt(%s)*WhittakerM(%s,%s,%s) - 2*%s*WhittakerM(%s-1/2,%s-1/2,%s) + (1+2*%s-2*%s)/(2*(1+2*%s))*WhittakerM(%s-1/2,%s+1/2,%s) = 0", m, x, k, m, x, m, k, m, x, m, k, m, k, m, x)},
		{"eq_2_5_2", fmt.Sprintf("2*%s*WhittakerM(%s-1/2,%s-1/2,%s) - sqrt(%s)*WhittakerM(%s,%s,%s) - 2*%s*WhittakerM(%s+1/2,%s-1/2,%s) = 0", m, k, m, x, x, k, m, x, m, k, m, x)},
		{"eq_2_5_3", fmt.Sprintf("(1+2*%s-2*%s)/(2*(1+2*%s))*WhittakerM(%s-1/2,%s+1/2,%s) + (2*%s-%s)/sqrt(%s)*WhittakerM(%s,%s,%s) - 2*%s*WhittakerM(%s+1/2,%s-1/2,%s) = 0", m, k, m, k, m, x, m, x, x, k, m, x, m, k, m, x)},
		{"eq_2_5_4", fmt.Sprintf("2*%s*WhittakerM(%s-1/2,%s-1/2,%s) + (2*%s+%s)/sqrt(%s)*WhittakerM(%s,%s,%s) - (1+2*%s+2*%s)/(2*(1+2*%s))*WhittakerM(%s+1/2,%s+1/2,%s) = 0", m, k, m, x, m, x, x, k, m, x, m, k, m, k, m, x)},
		{"eq_2_5_5", fmt.Sprintf("(1+2*%s-2*%s)/(2*(1+2*%s)*sqrt(%s))*WhittakerM(%s-1/2,%s+1/2,%s) - WhittakerM(%s,%s,%s) + (1+2*%s+2*%s)/(2*(1+2*%s)*sqrt(%s))*WhittakerM(%s+1/2,%s+1/2,%s) = 0", m, k, m, x, k, m, x, k, m, x, m, k, m, x, k, m, x)},
		{"eq_2_5_6", fmt.Sprintf("2*%s*WhittakerM(%s+1/2,%s-1/2,%s) - (2*%s)/sqrt(%s)*WhittakerM(%s,%s,%s) + (1+2*%s+2*%s)/(2*(1+2*%s))*WhittakerM(%s+1/2,%s+1/2,%s) = 0", m, k, m, x, m, x, k, m, x, m, k, m, k, m, x)},
		{"eq_2_5_7", fmt.Sprintf("(1+2*%s+2*%s)*WhittakerM(%s+1,%s,%s) - (1+2*%s-2*%s)*WhittakerM(%s-1,%s,%s) + 2*(%s-2*%s)*WhittakerM(%s,%s,%s) = 0", m, k, k, m, x, m, k, k, m, x, x, k, k, m, x)},
	}), nil
}

func WhittakerWRecurrencesString(kRaw, mRaw, xRaw string) (string, error) {
	k, err := normalizeSlaterTheoremArg(kRaw)
	if err != nil {
		return "", err
	}
	m, err := normalizeSlaterTheoremArg(mRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_5_8", fmt.Sprintf("WhittakerW(%s+1/2,%s,%s) - sqrt(%s)*WhittakerW(%s,%s-1/2,%s) - (%s-%s)*WhittakerW(%s-1/2,%s,%s) = 0", k, m, x, x, k, m, x, m, k, k, m, x)},
		{"eq_2_5_9", fmt.Sprintf("WhittakerW(%s+1/2,%s,%s) - sqrt(%s)*WhittakerW(%s,%s+1/2,%s) + (%s+%s)*WhittakerW(%s-1/2,%s,%s) = 0", k, m, x, x, k, m, x, m, k, k, m, x)},
		{"eq_2_5_10", fmt.Sprintf("2*%s*WhittakerW(%s,%s,%s) - sqrt(%s)*WhittakerW(%s+1/2,%s+1/2,%s) - sqrt(%s)*WhittakerW(%s+1/2,%s-1/2,%s) = 0", m, k, m, x, x, k, m, x, x, k, m, x)},
		{"eq_2_5_11", fmt.Sprintf("(2*%s-%s)*WhittakerW(%s,%s,%s) + WhittakerW(%s+1,%s,%s) - (%s-%s+1/2)*(%s+%s-1/2)*WhittakerW(%s-1,%s,%s) = 0", k, x, k, m, x, k, m, x, m, k, m, k, k, m, x)},
		{"eq_2_5_12", fmt.Sprintf("(%s-%s-1/2)*WhittakerW(%s-1/2,%s+1/2,%s) + (2*%s)/sqrt(%s)*WhittakerW(%s,%s,%s) + (1/2-%s-%s)*WhittakerW(%s-1/2,%s-1/2,%s) = 0", k, m, k, m, x, m, x, k, m, x, m, k, k, m, x)},
		{"eq_2_5_13", fmt.Sprintf("(%s+%s-1/2)*WhittakerW(%s-1/2,%s-1/2,%s) - (2*%s+%s)/sqrt(%s)*WhittakerW(%s,%s,%s) + WhittakerW(%s+1/2,%s+1/2,%s) = 0", k, m, k, m, x, m, x, x, k, m, x, k, m, x)},
		{"eq_2_5_14", fmt.Sprintf("(%s-%s-1/2)*WhittakerW(%s-1/2,%s+1/2,%s) + (2*%s-%s)/sqrt(%s)*WhittakerW(%s,%s,%s) + WhittakerW(%s+1/2,%s-1/2,%s) = 0", k, m, k, m, x, m, x, x, k, m, x, k, m, x)},
	}), nil
}

func WhittakerMAdditionString(kRaw, mRaw, xRaw, yRaw string) (string, error) {
	k, err := normalizeSlaterTheoremArg(kRaw)
	if err != nil {
		return "", err
	}
	m, err := normalizeSlaterTheoremArg(mRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_6_1", fmt.Sprintf("WhittakerM(%s,%s,%s+%s) = exp(-%s/2)*(%s/(%s+%s))^(%s-1/2) * %s", k, m, x, y, y, x, x, y, m, sumInf(fmt.Sprintf("(-2*%s)_n*(-1)^n*%s^n/(n!*%s^(n/2))*WhittakerM(%s-n/2,%s-n/2,%s)", m, y, x, k, m, x)))},
		{"eq_2_6_2", fmt.Sprintf("WhittakerM(%s,%s,%s+%s) = exp(-%s/2)*((%s+%s)/%s)^(1/2+%s) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*%s^n/(n!*%s^(n/2)*(1+2*%s)_n)*WhittakerM(%s-n/2,%s+n/2,%s)", m, k, y, x, m, k, m, x)))},
		{"eq_2_6_3", fmt.Sprintf("WhittakerM(%s,%s,%s+%s) = exp(-%s/2)*((%s+%s)/%s)^(%s) * %s", k, m, x, y, y, x, y, x, k, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*%s^n/n!*WhittakerM(%s-n,%s,%s)", m, k, y, k, m, x)))},
		{"eq_2_6_4", fmt.Sprintf("WhittakerM(%s,%s,%s+%s) = exp(%s/2)*((%s+%s)/%s)^(-%s+1/2) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(-2*%s)_n*(-1)^n*%s^n/(n!*%s^(n/2))*WhittakerM(%s+n/2,%s-n/2,%s)", m, y, x, k, m, x)))},
		{"eq_2_6_5", fmt.Sprintf("WhittakerM(%s,%s,%s+%s) = exp(%s/2)*((%s+%s)/%s)^(%s+1/2) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(1/2+%s+%s)_n*(-1)^n*%s^n/(n!*%s^(n/2)*(1+2*%s)_n)*WhittakerM(%s+n/2,%s+n/2,%s)", m, k, y, x, m, k, m, x)))},
		{"eq_2_6_6", fmt.Sprintf("WhittakerM(%s,%s,%s+%s) = exp(%s/2)*((%s+%s)/%s)^(-%s) * %s", k, m, x, y, y, x, y, x, k, sumInf(fmt.Sprintf("(1/2+%s+%s)_n*%s^n/n!*WhittakerM(%s+n,%s,%s)", m, k, y, k, m, x)))},
	}), nil
}

func WhittakerWAdditionString(kRaw, mRaw, xRaw, yRaw string) (string, error) {
	k, err := normalizeSlaterTheoremArg(kRaw)
	if err != nil {
		return "", err
	}
	m, err := normalizeSlaterTheoremArg(mRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_6_7", fmt.Sprintf("WhittakerW(%s,%s,%s+%s) = exp(-%s/2)*((%s+%s)/%s)^(%s+1/2) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*(-1)^n*%s^n/(n!*%s^(n/2))*WhittakerW(%s-n/2,%s+n/2,%s)", m, k, y, x, k, m, x)))},
		{"eq_2_6_8", fmt.Sprintf("WhittakerW(%s,%s,%s+%s) = exp(-%s/2)*((%s+%s)/%s)^(1/2-%s) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(1/2-%s-%s)_n*(-1)^n*%s^n/(n!*%s^(n/2))*WhittakerW(%s-n/2,%s-n/2,%s)", m, k, y, x, k, m, x)))},
		{"eq_2_6_9", fmt.Sprintf("WhittakerW(%s,%s,%s+%s) = exp(-%s/2)*((%s+%s)/%s)^(%s) * %s", k, m, x, y, y, x, y, x, k, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*(1/2-%s-%s)_n*(%s/(%s+%s))^n/n!*WhittakerW(%s-n,%s,%s)", m, k, m, k, y, x, y, k, m, x)))},
		{"eq_2_6_10", fmt.Sprintf("WhittakerW(%s,%s,%s+%s) = exp(%s/2)*((%s+%s)/%s)^(%s+1/2) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(-1)^n*%s^n/(n!*%s^(n/2))*WhittakerW(%s+n/2,%s+n/2,%s)", y, x, k, m, x)))},
		{"eq_2_6_11", fmt.Sprintf("WhittakerW(%s,%s,%s+%s) = exp(%s/2)*((%s+%s)/%s)^(1/2-%s) * %s", k, m, x, y, y, x, y, x, m, sumInf(fmt.Sprintf("(-1)^n*%s^n/(n!*%s^(n/2))*WhittakerW(%s+n/2,%s-n/2,%s)", y, x, k, m, x)))},
		{"eq_2_6_12", fmt.Sprintf("WhittakerW(%s,%s,%s+%s) = exp(%s/2)*(%s/(%s+%s))^(%s) * %s", k, m, x, y, y, x, x, y, k, sumInf(fmt.Sprintf("(-1)^n*(%s/(%s+%s))^n/n!*WhittakerW(%s+n,%s,%s)", y, x, y, k, m, x)))},
	}), nil
}

func WhittakerMMultiplicationString(kRaw, mRaw, xRaw, yRaw string) (string, error) {
	k, err := normalizeSlaterTheoremArg(kRaw)
	if err != nil {
		return "", err
	}
	m, err := normalizeSlaterTheoremArg(mRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_6_13", fmt.Sprintf("WhittakerM(%s,%s,%s*%s) = exp((1-%s)*%s/2)*%s^(1/2-%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(%s-1)^n*(-1)^n*(-2*%s)_n*%s^(n/2)/n!*WhittakerM(%s-n/2,%s-n/2,%s)", y, m, x, k, m, x)))},
		{"eq_2_6_14", fmt.Sprintf("WhittakerM(%s,%s,%s*%s) = exp((1-%s)*%s/2)*%s^(1/2+%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*(%s-1)^n*%s^(n/2)/(n!*(1+2*%s)_n)*WhittakerM(%s-n/2,%s+n/2,%s)", m, k, y, x, m, k, m, x)))},
		{"eq_2_6_15", fmt.Sprintf("WhittakerM(%s,%s,%s*%s) = exp((1-%s)*%s/2)*%s^(%s) * %s", k, m, x, y, y, x, y, k, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*(%s-1)^n*%s^n/n!*WhittakerM(%s-n,%s,%s)", m, k, y, x, k, m, x)))},
		{"eq_2_6_16", fmt.Sprintf("WhittakerM(%s,%s,%s*%s) = exp((%s-1)*%s/2)*%s^(1/2-%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(%s-1)^n*(-1)^n*(-2*%s)_n*%s^(n/2)/n!*WhittakerM(%s+n/2,%s-n/2,%s)", y, m, x, k, m, x)))},
		{"eq_2_6_17", fmt.Sprintf("WhittakerM(%s,%s,%s*%s) = exp((%s-1)*%s/2)*%s^(1/2+%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(1/2+%s+%s)_n*(%s-1)^n*(-1)^n*%s^(n/2)/(n!*(1+2*%s)_n)*WhittakerM(%s+n/2,%s+n/2,%s)", m, k, y, x, m, k, m, x)))},
		{"eq_2_6_18", fmt.Sprintf("WhittakerM(%s,%s,%s*%s) = exp((%s-1)*%s/2)*%s^(-%s) * %s", k, m, x, y, y, x, y, k, sumInf(fmt.Sprintf("(1/2+%s+%s)_n*(%s-1)^n/(n!*%s^n)*WhittakerM(%s+n,%s,%s)", m, k, y, y, k, m, x)))},
	}), nil
}

func WhittakerWMultiplicationString(kRaw, mRaw, xRaw, yRaw string) (string, error) {
	k, err := normalizeSlaterTheoremArg(kRaw)
	if err != nil {
		return "", err
	}
	m, err := normalizeSlaterTheoremArg(mRaw)
	if err != nil {
		return "", err
	}
	x, err := normalizeSlaterTheoremArg(xRaw)
	if err != nil {
		return "", err
	}
	y, err := normalizeSlaterTheoremArg(yRaw)
	if err != nil {
		return "", err
	}
	return formatSlaterTheoremBundle([]slaterTheoremEntry{
		{"eq_2_6_19", fmt.Sprintf("WhittakerW(%s,%s,%s*%s) = exp((1-%s)*%s/2)*%s^(1/2+%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*(1-%s)^n*%s^(n/2)/n!*WhittakerW(%s-n/2,%s+n/2,%s)", m, k, y, x, k, m, x)))},
		{"eq_2_6_20", fmt.Sprintf("WhittakerW(%s,%s,%s*%s) = exp((1-%s)*%s/2)*%s^(1/2-%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(1/2-%s-%s)_n*(1-%s)^n*%s^(n/2)/n!*WhittakerW(%s-n/2,%s-n/2,%s)", m, k, y, x, k, m, x)))},
		{"eq_2_6_21", fmt.Sprintf("WhittakerW(%s,%s,%s*%s) = exp((1-%s)*%s/2)*%s^(%s) * %s", k, m, x, y, y, x, y, k, sumInf(fmt.Sprintf("(1/2+%s-%s)_n*(1/2-%s-%s)_n*(%s-1)^n*%s^n/n!*WhittakerW(%s-n,%s,%s)", m, k, m, k, y, x, k, m, x)))},
		{"eq_2_6_22", fmt.Sprintf("WhittakerW(%s,%s,%s*%s) = exp((%s-1)*%s/2)*%s^(1/2+%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(1-%s)^n*%s^(n/2)/n!*WhittakerW(%s+n/2,%s+n/2,%s)", y, x, k, m, x)))},
		{"eq_2_6_23", fmt.Sprintf("WhittakerW(%s,%s,%s*%s) = exp((%s-1)*%s/2)*%s^(1/2-%s) * %s", k, m, x, y, y, x, y, m, sumInf(fmt.Sprintf("(1-%s)^n*%s^(n/2)/n!*WhittakerW(%s+n/2,%s-n/2,%s)", y, x, k, m, x)))},
		{"eq_2_6_24", fmt.Sprintf("WhittakerW(%s,%s,%s*%s) = exp((%s-1)*%s/2)*%s^(%s) * %s", k, m, x, y, y, x, y, k, sumInf(fmt.Sprintf("(%s-1)^n*(-1)^n/(n!*%s^n)*WhittakerW(%s+n,%s,%s)", y, y, k, m, x)))},
	}), nil
}
