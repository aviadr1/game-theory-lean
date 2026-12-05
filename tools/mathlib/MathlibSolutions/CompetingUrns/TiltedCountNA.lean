module

public import MathlibProblems.CompetingUrns.TiltedCountNA
public import research.IntervalUrns.IntervalTheorem

public section

namespace MathlibSolutions.CompetingUrns.TiltedCountNA

/-- Compare exact count slices under every further threshold restriction, then
apply the grouped Feder–Mihail theorem to arbitrary disjoint sets of urns. -/
theorem proof : MathlibProblems.CompetingUrns.TiltedCountNA.statement :=
  IntervalUrns.tilted_NA_of_orientation_bounds IntervalUrns.orientation_bound

end MathlibSolutions.CompetingUrns.TiltedCountNA
