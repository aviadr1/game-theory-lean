module

public import MathlibSolutions.CompetingUrns.TiltedCountNA
public import MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts

public section

namespace MathlibSolutions.CompetingUrns.IntervalReportsCNA

/-- Reporting an interval restricts its occupancy weight to a consecutive
set of counts, so the tilted-count theorem still applies after conditioning. -/
theorem proof : MathlibProblems.CompetingUrns.IntervalReportsCNA.statement :=
  MathlibSolutions.CompetingUrns.IntervalReportsFromTiltedCounts.proof
    MathlibSolutions.CompetingUrns.TiltedCountNA.proof

end MathlibSolutions.CompetingUrns.IntervalReportsCNA
