module

public import MathlibProblems.CompetingUrns.IntervalReportsCNA

@[expose] public section

namespace MathlibProblems.CompetingUrns.IntervalReportsFromTiltedCounts

open IntervalUrns

def statement : Prop :=
  MathlibProblems.CompetingUrns.TiltedCountNA.statement → MathlibProblems.CompetingUrns.IntervalReportsCNA.statement

end MathlibProblems.CompetingUrns.IntervalReportsFromTiltedCounts
