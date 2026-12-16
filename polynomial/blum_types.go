package polynomial

import "fmt"

type blumStatus string

const (
	blumStatusProvedFeasible       blumStatus = "proved_feasible"
	blumStatusProvedInfeasible     blumStatus = "proved_infeasible"
	blumStatusCertifiedApproximate blumStatus = "certified_approximate"
	blumStatusSemidecidableUnknown blumStatus = "semidecidable_unknown"
	blumStatusUnsupported          blumStatus = "unsupported"
)

type blumFeasibilityResult struct {
	Status      blumStatus
	Domain      string
	Method      string
	BasisSize   int
	Certificate []string
	Notes       []string
}

type blumRootCertificationResult struct {
	Status     blumStatus
	Method     string
	Point      complex128
	Value      complex128
	Derivative complex128
	Alpha      float64
	Beta       float64
	Gamma      float64
	Bound      float64
	Safe       bool
}

type blumHomotopyResult struct {
	Status        blumStatus
	Method        string
	Root          complex128
	Value         complex128
	Alpha         float64
	Bound         float64
	AcceptedSteps int
	NewtonSteps   int
	MinStep       float64
	MaxStep       float64
	FinalT        float64
}

type blumLinearConditionResult struct {
	Status             blumStatus
	Condition          float64
	SigmaMin           float64
	SigmaMax           float64
	DistanceSingular   float64
	ReciprocalDistance float64
	LostDigits         float64
}

type blumSystemConditionResult struct {
	Status                 blumStatus
	Method                 string
	SystemNorm             float64
	ProjectivePointNorm    float64
	Condition              float64
	DistanceToIllPosedness float64
	Degrees                []int
}

type blumRootDiagnosticsResult struct {
	Status            blumStatus
	Degree            int
	Discriminant      string
	Resultant         string
	RepeatedRoot      bool
	SquarefreeDegree  int
	MultipleRootCount int
}

func formatBlumFields(fields ...string) string {
	return "{\n  " + joinNonEmpty(fields, ",\n  ") + "\n}"
}

func joinNonEmpty(parts []string, sep string) string {
	out := make([]string, 0, len(parts))
	for _, part := range parts {
		if part == "" {
			continue
		}
		out = append(out, part)
	}
	return stringsJoin(out, sep)
}

func stringsJoin(parts []string, sep string) string {
	if len(parts) == 0 {
		return ""
	}
	out := parts[0]
	for i := 1; i < len(parts); i++ {
		out += sep + parts[i]
	}
	return out
}

func formatStatus(status blumStatus) string {
	return fmt.Sprintf("status = %s", string(status))
}
