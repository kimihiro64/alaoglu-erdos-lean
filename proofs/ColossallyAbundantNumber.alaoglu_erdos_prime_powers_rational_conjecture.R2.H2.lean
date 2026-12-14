import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Curves.Connectivity
import OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Cover.Perfect
import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier
import OAI.NumberTheory.Transcendence.Curves.Localization.Packet
import OAI.NumberTheory.Transcendence.Curves.Paths.Affine
import OAI.NumberTheory.Transcendence.Curves.Paths.Riemann
import OAI.NumberTheory.Transcendence.Curves.Paths.SheetBounds
import OAI.NumberTheory.Transcendence.Curves.Perfect
import OAI.NumberTheory.Transcendence.Curves.RCost.Height
import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.TransferProof
import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowProof
import OAI.NumberTheory.Transcendence.Drive.Closure
import OAI.NumberTheory.Transcendence.Drive.Path
import OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Path
import OAI.NumberTheory.Transcendence.Exponential.Instructions.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.Kummer.Numerical
import OAI.NumberTheory.Transcendence.Exponential.Kummer.PathSystem
import OAI.NumberTheory.Transcendence.Exponential.Lift.Close
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Descend
import OAI.NumberTheory.Transcendence.Exponential.Probe.Primes
import OAI.NumberTheory.Transcendence.Exponential.Readout.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz

-- Selected verbatim from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveCoord :=
  @OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCover :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCover.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled :
    OAI.NumberTheory.Transcendence.Curves.PerfectCover :=
  @OAI.NumberTheory.Transcendence.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeCover.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Perfect.assembled :
    OAI.NumberTheory.Transcendence.Curves.Perfect :=
  @OAI.NumberTheory.Transcendence.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.PerfectCover.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assembled.{0})

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.Clopen :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled :
    OAI.NumberTheory.Transcendence.Curves.Shrinking :=
  @OAI.NumberTheory.Transcendence.Curves.Shrinking.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeCurve :=
  @OAI.NumberTheory.Transcendence.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean
theorem OAI.NumberTheory.Transcendence.Drive.Closure.assembled :
    OAI.NumberTheory.Transcendence.Drive.Closure :=
  @OAI.NumberTheory.Transcendence.Drive.assemblyStepClosure

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.SpectralKit.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.Transcendence.Curves.RCost.DetCost :=
  @OAI.NumberTheory.Transcendence.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQuant.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.CarrierClaim.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean
theorem OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled :
    OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim :=
  @OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.KernelClaim.assembled)


-- lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean
theorem OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.Transcendence.Curves.CoverReadyQual :=
  @OAI.NumberTheory.Transcendence.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim.assembled)


-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CharacterInputs.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Windows :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.Supply :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Windows.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

-- lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean
theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/LogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.Transcendence.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Readout.NoApprox.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Instructions.NoColumn.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Lift.NoLift.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled :
    OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction :=
  @OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.PathCharacterObstruction.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.Kummer.Obstruction.assembled)

-- lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean
theorem OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.Exponential.LogAI.{«u»} :=
  @OAI.NumberTheory.Transcendence.Exponential.LogAI.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.Exponential.LogAIScaled.assembled.{«u»})

-- Credit: @kimihiro64
/-!
# Two rational logarithm obstructions

Adapted from the projection argument in OpenAI's MixedTate/Four.lean at
0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0. Only a homogeneous
identity is needed here, so specializing the span needs no constant term.
-/

namespace RationalLogarithms

open MvPolynomial

private theorem specialize {ι : Type} {v : ι → ℂ} (h : AlgebraicIndependent ℚ v)
    {a b c d : ℂ}
    (ha : a ∈ Submodule.span ℚ (Set.range v))
    (hb : b ∈ Submodule.span ℚ (Set.range v))
    (hc : c ∈ Submodule.span ℚ (Set.range v))
    (hd : d ∈ Submodule.span ℚ (Set.range v))
    (eqn : a * d = b * c) (f : ℂ →ₗ[ℚ] ℂ) : f a * f d = f b * f c := by
  let w i := f (v i)
  have lift {x} (hx : x ∈ Submodule.span ℚ (Set.range v)) :
      ∃ P : MvPolynomial ι ℚ, aeval v P = x ∧ aeval w P = f x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨X i, aeval_X _ _, aeval_X _ _⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P,hP,kP⟩ := hx
      obtain ⟨Q,hQ,kQ⟩ := hy
      exact ⟨P+Q, by rw [map_add, hP, hQ], by rw [map_add, kP, kQ, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨P,hP,kP⟩ := hx
      exact ⟨r • P, by rw [map_smul, hP], by rw [map_smul, kP, map_smul]⟩
  obtain ⟨A,hA,kA⟩ := lift ha
  obtain ⟨B,hB,kB⟩ := lift hb
  obtain ⟨C,hC,kC⟩ := lift hc
  obtain ⟨D,hD,kD⟩ := lift hd
  have e : A * D = B * C := h (by rw [map_mul, map_mul, hA, hB, hC, hD]; exact eqn)
  rw [← kA, ← kB, ← kC, ← kD, ← map_mul, e, map_mul]

private theorem project {ι : Type} {w : ι → ℂ} (h : AlgebraicIndependent ℚ w)
    {a b c d : ℂ}
    (ha : a ∈ Submodule.span ℚ (Set.range w))
    (hb : b ∈ Submodule.span ℚ (Set.range w))
    (hc : c ∈ Submodule.span ℚ (Set.range w))
    (hd : d ∈ Submodule.span ℚ (Set.range w)) (eqn : a * d = b * c) :
    (∃ t : ℚ, t • a = b) ∨ (∃ t : ℚ, t • a = c) := by
  let S := Submodule.span ℚ {a}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  have e := specialize h ha hb hc hd eqn f
  rw [(hf _).mpr (Submodule.mem_span_singleton_self _), zero_mul, eq_comm,
    mul_eq_zero, hf, hf] at e
  simpa only [S, Submodule.mem_span_singleton] using e

private theorem clear_ratio {x y : ℝ} (t : ℚ) (h : t • (x : ℂ) = (y : ℂ)) :
    (t.num : ℝ) * x = (t.den : ℝ) * y := by
  have e : (t : ℝ) * x = y := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast, Rat.smul_def] using h
  have ht : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num t
  rw [← ht, ← e]
  ring

open OAI.NumberTheory.Transcendence

private theorem rational_rectangle (a b c d : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (eqn : Real.log (a : ℝ) * Real.log (d : ℝ) =
      Real.log (b : ℝ) * Real.log (c : ℝ)) :
    (∃ t : ℚ, t • (Real.log (a : ℝ) : ℂ) = (Real.log (b : ℝ) : ℂ)) ∨
    (∃ t : ℚ, t • (Real.log (a : ℝ) : ℂ) = (Real.log (c : ℝ) : ℂ)) := by
  let L := {z : ℂ | Complex.exp z ∈ qbar}
  obtain ⟨v, hv, hs, hi⟩ := exists_linearIndependent ℚ L
  have ai := Exponential.LogAI.assembled.{0} _ _ (fun i => hv i.2) hi
  have mem (r : ℚ) (hr : 0 < r) :
      (Real.log (r : ℝ) : ℂ) ∈ Submodule.span ℚ (Set.range ((↑) : v → ℂ)) := by
    rw [Subtype.range_coe_subtype]
    change (Real.log (r : ℝ) : ℂ) ∈ Submodule.span ℚ v
    rw [hs]
    apply Submodule.subset_span
    change Complex.exp (Real.log (r : ℝ) : ℂ) ∈ qbar
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hr)]
    apply mem_algebraicClosure_iff.mpr
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r
  exact project (ai.restrictScalars (algebraMap ℚ qbar).injective)
    (mem a ha) (mem b hb) (mem c hc) (mem d hd) (by exact_mod_cast eqn)

end RationalLogarithms

open RationalLogarithms

theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.H2 := by
  intro u v r s hu hv hr hs lin eq
  rcases rational_rectangle u v r s hu hv hr hs eq with ⟨t, ht⟩ | ⟨t, ht⟩
  · have e := clear_ratio t ht
    have z := (lin t.num (-(t.den : ℤ)) 0 0 (by push_cast; rw [e]; ring)).2.1
    have := t.den_pos
    omega
  · have e := clear_ratio t ht
    have z := (lin t.num 0 t.den 0 (by push_cast; rw [e]; ring)).2.2.1
    have := t.den_pos
    omega
