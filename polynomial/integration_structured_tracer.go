package polynomial

type StructuredTracer struct {
	sectionStack   []string
	integrationVar string
	entries        []IntegrationTraceEntry
	exactHeuristic *ExactHeuristicCertificate
}

// ExactHeuristicCertificate transports a theorem-backed certificate from the
// string-level dispatcher to IntegrateExpr.  It is deliberately separate from
// human-readable trace entries so verification policy never depends on trace text.
type ExactHeuristicCertificate struct {
	Method string
	Reason string
}

func NewStructuredTracer(variable string) *StructuredTracer {
	if variable == "" {
		variable = "x"
	}
	return &StructuredTracer{
		sectionStack:   []string{},
		integrationVar: variable,
		entries:        []IntegrationTraceEntry{},
	}
}

func (t *StructuredTracer) RecordExactHeuristicCertificate(method, reason string) {
	if t == nil || method == "" {
		return
	}
	t.exactHeuristic = &ExactHeuristicCertificate{Method: method, Reason: reason}
}

func (t *StructuredTracer) ExactHeuristicCertificate() (*ExactHeuristicCertificate, bool) {
	if t == nil || t.exactHeuristic == nil {
		return nil, false
	}
	copy := *t.exactHeuristic
	return &copy, true
}

func (t *StructuredTracer) AddStep(title, description, formula string) {
	t.entries = append(t.entries, IntegrationTraceEntry{
		Type:        IntegrationTraceStep,
		Title:       title,
		Description: description,
		Formula:     formula,
		Depth:       len(t.sectionStack),
		Path:        append([]string(nil), t.sectionStack...),
	})
}

func (t *StructuredTracer) PushSection(title string) {
	t.sectionStack = append(t.sectionStack, title)
	t.entries = append(t.entries, IntegrationTraceEntry{
		Type:  IntegrationTraceSectionStart,
		Title: title,
		Depth: len(t.sectionStack) - 1,
		Path:  append([]string(nil), t.sectionStack...),
	})
}

func (t *StructuredTracer) PopSection() {
	if len(t.sectionStack) == 0 {
		return
	}
	title := t.sectionStack[len(t.sectionStack)-1]
	path := append([]string(nil), t.sectionStack...)
	t.entries = append(t.entries, IntegrationTraceEntry{
		Type:  IntegrationTraceSectionEnd,
		Title: title,
		Depth: len(t.sectionStack) - 1,
		Path:  path,
	})
	t.sectionStack = t.sectionStack[:len(t.sectionStack)-1]
}

func (t *StructuredTracer) SetIntegrationVar(v string) {
	if v == "" {
		return
	}
	t.integrationVar = v
}

func (t *StructuredTracer) GetIntegrationVar() string {
	if t.integrationVar == "" {
		return "x"
	}
	return t.integrationVar
}

func (t *StructuredTracer) Progress(message string) {
	t.entries = append(t.entries, IntegrationTraceEntry{
		Type:    IntegrationTraceProgress,
		Message: message,
		Depth:   len(t.sectionStack),
		Path:    append([]string(nil), t.sectionStack...),
	})
}

func (t *StructuredTracer) Entries() []IntegrationTraceEntry {
	if len(t.entries) == 0 {
		return nil
	}
	out := make([]IntegrationTraceEntry, len(t.entries))
	copy(out, t.entries)
	for i := range out {
		out[i].Path = append([]string(nil), out[i].Path...)
	}
	return out
}
