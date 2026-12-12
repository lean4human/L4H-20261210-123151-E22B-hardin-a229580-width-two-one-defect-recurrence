-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229580Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem hardinA229580_tail_agrees {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Fin k → Fin q) (rs : List (Fin k → Fin q)) :
    hardinA229580TailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [hardinA229580TailDefects, DefectTransfer.tailDefects, ih,
      hardinA229580BondDefects, DefectTransfer.bondDefects]

private theorem hardinA229580_defects_agree {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Fin k → Fin q)) :
    hardinA229580Defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [hardinA229580Defects, DefectTransfer.defects, hardinA229580_tail_agrees,
      hardinA229580BondDefects, DefectTransfer.bondDefects]

private theorem hardinA229580_count_agrees (n : ℕ) :
    hardinA229580Count n = HardinA229580Strip.a n := by
  unfold hardinA229580Count HardinA229580Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, hardinA229580_defects_agree] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardinA229580_count_agrees] using HardinA229580Strip.result n
