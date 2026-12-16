package polynomial

import (
	"strings"
)

type diffusionProcessCertificate struct {
	raw                  string
	class                string
	display              string
	continuousTime       bool
	continuousPaths      bool
	strongMarkov         bool
	diffusion            bool
	implementedTransform string
	source               string
}

type stoppingTimeCertificate struct {
	raw                    string
	kind                   string
	display                string
	stoppingTime           string
	futureDependent        bool
	dependsOnlyOnPast      string
	identifiedAtOccurrence string
	reason                 string
	source                 string
}

func DiffusionProcessDataString(processExpr string) (string, error) {
	cert := classifyDiffusionProcess(processExpr)
	if cert.class == "unsupported" {
		return formatBlumFields(
			"process = "+strings.TrimSpace(processExpr),
			"process_class = unsupported",
			"continuous_time = unknown",
			"continuous_paths = unknown",
			"strong_markov = unknown",
			"diffusion_process = unknown",
			"certificate = no implemented Brownian-family definition matched",
			"source = M343 Book 5 lines 3518-3548",
		), nil
	}
	return formatBlumFields(
		"process = "+cert.display,
		"process_class = "+cert.class,
		"continuous_time = "+boolString(cert.continuousTime),
		"continuous_paths = "+boolString(cert.continuousPaths),
		"strong_markov = "+boolString(cert.strongMarkov),
		"diffusion_process = "+boolString(cert.diffusion),
		"implemented_transform = "+cert.implementedTransform,
		"certificate = continuous-time process + continuous paths + strong Markov property",
		"source = "+cert.source,
	), nil
}

func StoppingTimeDataString(timeExpr, processExpr string) (string, error) {
	process := classifyDiffusionProcess(processExpr)
	timeCert := classifyStoppingTime(timeExpr)
	fields := []string{
		"time = " + strings.TrimSpace(timeExpr),
		"process = " + strings.TrimSpace(processExpr),
		"process_class = " + process.class,
		"stopping_time = " + timeCert.stoppingTime,
		"future_dependent = " + boolString(timeCert.futureDependent),
		"depends_only_on_past = " + timeCert.dependsOnlyOnPast,
		"identified_at_occurrence = " + timeCert.identifiedAtOccurrence,
		"certificate_kind = " + timeCert.kind,
		"reason = " + timeCert.reason,
		"source = " + timeCert.source,
	}
	if process.class == "unsupported" {
		fields = append(fields, "process_note = stopping-time certificate is syntactic because the process is not one of the implemented Brownian-family filtrations")
	}
	return formatBlumFields(fields...), nil
}

func StrongMarkovDataString(processExpr, timeExpr string) (string, error) {
	process := classifyDiffusionProcess(processExpr)
	timeCert := classifyStoppingTime(timeExpr)
	fields := []string{
		"process = " + strings.TrimSpace(processExpr),
		"process_class = " + process.class,
		"time = " + strings.TrimSpace(timeExpr),
		"stopping_time = " + timeCert.stoppingTime,
		"strong_markov_process = " + boolOrUnknown(process.class != "unsupported", process.strongMarkov),
	}
	switch {
	case process.class == "unsupported":
		fields = append(fields,
			"strong_markov_applicable = unknown",
			"post_time_law = not certified",
			"reason = no implemented Brownian-family process definition matched",
		)
	case timeCert.stoppingTime == "true" && process.strongMarkov:
		fields = append(fields,
			"strong_markov_applicable = true",
			"post_time_law = "+postStoppingTimeLaw(process.class),
			"independent_of_past_before_time = true",
			"reason = the declared time is certified as a stopping time, so the strong Markov property applies",
		)
	case timeCert.stoppingTime == "false":
		fields = append(fields,
			"strong_markov_applicable = false",
			"post_time_law = constrained_by_future_event",
			"independent_of_past_before_time = false",
			"reason = "+timeCert.reason,
		)
	default:
		fields = append(fields,
			"strong_markov_applicable = unknown",
			"post_time_law = not certified",
			"reason = the random time form was not certified as a stopping time",
		)
	}
	fields = append(fields, "source = M343 Book 5 lines 3532-3548")
	return formatBlumFields(fields...), nil
}

func classifyDiffusionProcess(processExpr string) diffusionProcessCertificate {
	raw := strings.TrimSpace(processExpr)
	norm := normalizeDiffusionToken(raw)
	switch norm {
	case "brownian", "ordinarybrownian", "brownianmotion", "ordinarybrownianmotion", "wiener", "wienerprocess", "wienermotion", "x(t)":
		return diffusionProcessCertificate{
			raw:                  raw,
			class:                "brownian",
			display:              "ordinary Brownian motion",
			continuousTime:       true,
			continuousPaths:      true,
			strongMarkov:         true,
			diffusion:            true,
			implementedTransform: "identity",
			source:               "M343 Book 5 lines 3518-3548",
		}
	case "driftedbrownian", "brownianwithdrift", "driftedbrownianmotion", "d(t)":
		return diffusionProcessCertificate{
			raw:                  raw,
			class:                "drifted_brownian",
			display:              "Brownian motion with drift",
			continuousTime:       true,
			continuousPaths:      true,
			strongMarkov:         true,
			diffusion:            true,
			implementedTransform: "affine drift transform D(t)=mu*t+X(t)",
			source:               "M343 Book 5 lines 3441-3457 and 3518-3548",
		}
	case "geometricbrownian", "geometricbrownianmotion", "gbm", "z(t)":
		return diffusionProcessCertificate{
			raw:                  raw,
			class:                "geometric_brownian",
			display:              "geometric Brownian motion",
			continuousTime:       true,
			continuousPaths:      true,
			strongMarkov:         true,
			diffusion:            true,
			implementedTransform: "continuous exponential transform Z(t)=Z0*exp(X(t))",
			source:               "M343 Book 5 lines 3466-3480 and 3518-3548",
		}
	default:
		return diffusionProcessCertificate{raw: raw, class: "unsupported"}
	}
}

func classifyStoppingTime(timeExpr string) stoppingTimeCertificate {
	raw := strings.TrimSpace(timeExpr)
	norm := normalizeDiffusionToken(raw)
	if isFutureDependentBrownianTime(norm) {
		return stoppingTimeCertificate{
			raw:                    raw,
			kind:                   "future_dependent_time",
			display:                raw,
			stoppingTime:           "false",
			futureDependent:        true,
			dependsOnlyOnPast:      "false",
			identifiedAtOccurrence: "false",
			reason:                 "deciding this time requires future path information after the candidate time",
			source:                 "M343 Book 5 lines 3526-3532",
		}
	}
	if isFirstHittingTime(raw, norm) {
		return stoppingTimeCertificate{
			raw:                    raw,
			kind:                   "first_hitting_time",
			display:                raw,
			stoppingTime:           "true",
			futureDependent:        false,
			dependsOnlyOnPast:      "true",
			identifiedAtOccurrence: "true",
			reason:                 "the first attainment time is identified at the instant the level is reached",
			source:                 "M343 Book 5 lines 3532-3540",
		}
	}
	if isDeterministicTime(raw, norm) {
		return stoppingTimeCertificate{
			raw:                    raw,
			kind:                   "deterministic_time",
			display:                raw,
			stoppingTime:           "true",
			futureDependent:        false,
			dependsOnlyOnPast:      "true",
			identifiedAtOccurrence: "true",
			reason:                 "a fixed preselected time is known without future path information",
			source:                 "M343 Book 5 lines 3526-3532",
		}
	}
	return stoppingTimeCertificate{
		raw:                    raw,
		kind:                   "unsupported_time_form",
		display:                raw,
		stoppingTime:           "unknown",
		futureDependent:        false,
		dependsOnlyOnPast:      "unknown",
		identifiedAtOccurrence: "unknown",
		reason:                 "no source-backed syntactic stopping-time rule matched",
		source:                 "M343 Book 5 lines 3532-3540",
	}
}

func normalizeDiffusionToken(raw string) string {
	s := strings.ToLower(strings.TrimSpace(raw))
	replacer := strings.NewReplacer(
		" ", "",
		"\t", "",
		"\n", "",
		"\r", "",
		"_", "",
		"-", "",
		"'", "",
		"\"", "",
		"`", "",
	)
	return replacer.Replace(s)
}

func isFirstHittingTime(raw, norm string) bool {
	rawLower := strings.ToLower(strings.TrimSpace(raw))
	if strings.HasPrefix(norm, "w(") || strings.HasPrefix(norm, "w{") || strings.HasPrefix(norm, "w[") || strings.HasPrefix(rawLower, "w_") {
		return true
	}
	prefixes := []string{
		"hit(",
		"hitting(",
		"firsthit(",
		"firsthitting(",
		"hittingtime(",
		"firsthittingtime(",
		"firstattain(",
		"firstattainment(",
		"firstpassage(",
		"firstpassagetime(",
	}
	for _, prefix := range prefixes {
		if strings.HasPrefix(norm, prefix) {
			return true
		}
	}
	return strings.Contains(norm, "firsttime") && (strings.Contains(norm, "hit") || strings.Contains(norm, "attain"))
}

func isFutureDependentBrownianTime(norm string) bool {
	if strings.Contains(norm, "last") && strings.Contains(norm, "before") {
		return true
	}
	if strings.Contains(norm, "future") {
		return true
	}
	return strings.Contains(norm, "beforefirst") && (strings.Contains(norm, "zero") || strings.Contains(norm, "return"))
}

func isDeterministicTime(raw, norm string) bool {
	if _, err := parseNonNegativeRat(raw, "deterministic time"); err == nil {
		return true
	}
	return strings.HasPrefix(norm, "fixed(") || strings.HasPrefix(norm, "constant(") || strings.HasPrefix(norm, "deterministic(")
}

func boolOrUnknown(known, v bool) string {
	if !known {
		return "unknown"
	}
	return boolString(v)
}

func postStoppingTimeLaw(processClass string) string {
	switch processClass {
	case "brownian":
		return "brownian_from_stopped_state"
	case "drifted_brownian":
		return "drifted_brownian_from_stopped_state"
	case "geometric_brownian":
		return "geometric_brownian_from_stopped_state"
	default:
		return "not certified"
	}
}
