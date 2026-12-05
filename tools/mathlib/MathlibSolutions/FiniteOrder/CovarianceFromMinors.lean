module


public import MathlibProblems.FiniteOrder.CovarianceFromMinors
public import MathlibSolutions.FiniteOrder.WeightedTest

public section
namespace MathlibSolutions.FiniteOrder.CovarianceFromMinors
theorem proof : MathlibProblems.FiniteOrder.CovarianceFromMinors.statement := by
  intro m n w h f g hf hg
  apply MathlibSolutions.FiniteOrder.WeightedTest.proof (fun i => ∑ a, w i a) (fun i => ∑ a, g a * w i a) f hf
  intro i j hij
  simpa only [mul_comm] using MathlibSolutions.FiniteOrder.WeightedTest.proof (w i) (w j) g hg (h i j hij)
end MathlibSolutions.FiniteOrder.CovarianceFromMinors
