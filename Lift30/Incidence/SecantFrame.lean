module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # Locating points by a finite family of secant times

Time labels are used only through their real values. The points outside
the anchor family need not themselves be in general position. -/

@[expose] public section

noncomputable section
namespace Lift30

variable {I : Type*}

def secTime (v u : I → ℝ) (i j : I) : ℝ := (u i - u j)/(v i - v j)

def normV (v : I → ℝ) (a b i : I) : ℝ := (v i - v a)/(v b - v a)

def normU (v u : I → ℝ) (a b i : I) : ℝ := (u i - u a)/(v b - v a)

/-- Membership in the fixed affine coordinate chart determined by a,b. -/
def Chart (K : IntermediateField ℚ ℝ) (v u : I → ℝ) (a b i : I) : Prop :=
  normV v a b i ∈ K ∧ normU v u a b i ∈ K

/-- Slopes from the target to a specified triple lie in the given clock. -/
def SeesTriple (v u : I → ℝ) (D : Set ℝ) (H : Set I) (p : I) : Prop :=
  ∃ i ∈ H, ∃ j ∈ H, ∃ k ∈ H, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    secTime v u p i ∈ D ∧ secTime v u p j ∈ D ∧ secTime v u p k ∈ D

/-- Anchors have mutual directions in D and no three are collinear.
Each target sees a triple, possibly a different one for each target. -/
def SecantFrame (v u : I → ℝ) (D : Set ℝ) (p q : I) : Prop :=
  ∃ H : Set I,
    (∀ i ∈ H, ∀ j ∈ H, i ≠ j → secTime v u i j ∈ D) ∧
    (∀ i ∈ H, ∀ j ∈ H, ∀ k ∈ H, i ≠ j → i ≠ k → j ≠ k →
      secTime v u i j ≠ secTime v u i k) ∧
    SeesTriple v u D H p ∧ SeesTriple v u D H q

variable {v u : I → ℝ} {K : IntermediateField ℚ ℝ} {a b i j k p q : I}

theorem secTime_eq (hv : Function.Injective v) (u : I → ℝ) (i j : I) :
    u i - u j = secTime v u i j * (v i - v j) := by
  by_cases he : i = j
  · simp [he]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr (hv.ne he))).symm

theorem norm_secant (hv : Function.Injective v) (u : I → ℝ) (a b i j : I) :
    normU v u a b i - normU v u a b j =
      secTime v u i j * (normV v a b i - normV v a b j) := by
  unfold normU normV
  rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    secTime_eq hv u i j, mul_div_assoc]

theorem normV_injective (hv : Function.Injective v) (hab : a ≠ b) :
    Function.Injective (normV v a b) := by
  intro i j he
  apply hv
  unfold normV at he
  exact sub_left_injective ((div_left_inj₀ (sub_ne_zero.mpr (hv.ne hab.symm))).mp he)

theorem Chart.left (K : IntermediateField ℚ ℝ) (v u : I → ℝ) (a b : I) :
    Chart K v u a b a := by
  simp [Chart,normV,normU]

theorem Chart.right (hv : Function.Injective v) (hab : a ≠ b) (hba : secTime v u b a ∈ K) :
    Chart K v u a b b := by
  exact ⟨by rw [normV, div_self (sub_ne_zero.mpr (hv.ne hab.symm))]; exact K.one_mem, hba⟩

/-- Solving the intersection of two nonparallel lines. -/
theorem Chart.meet (hv : Function.Injective v)
    (hi : Chart K v u a b i) (hj : Chart K v u a b j)
    (hpi : secTime v u p i ∈ K) (hpj : secTime v u p j ∈ K)
    (hne : secTime v u p i ≠ secTime v u p j) :
    Chart K v u a b p := by
  have ei := norm_secant hv u a b p i
  have ej := norm_secant hv u a b p j
  have ev : normV v a b p =
      (normU v u a b j - normU v u a b i +
      secTime v u p i * normV v a b i - secTime v u p j * normV v a b j) /
      (secTime v u p i - secTime v u p j) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    linarith only [ei, ej]
  have hV : normV v a b p ∈ K := by
    rw [ev]
    exact K.div_mem (K.sub_mem (K.add_mem (K.sub_mem hj.2 hi.2) (K.mul_mem hpi hi.1))
      (K.mul_mem hpj hj.1)) (K.sub_mem hpi hpj)
  refine ⟨hV, ?_⟩
  rw [sub_eq_iff_eq_add.mp ei]
  exact K.add_mem (K.mul_mem hpi (K.sub_mem hV hi.1)) hi.2

theorem Chart.secant (hv : Function.Injective v) (hab : a ≠ b)
    (hi : Chart K v u a b i) (hj : Chart K v u a b j) :
    secTime v u i j ∈ K := by
  by_cases he : i = j
  · simp [he, secTime]
  have ht : secTime v u i j = (normU v u a b i - normU v u a b j) /
      (normV v a b i - normV v a b j) :=
    (eq_div_iff (sub_ne_zero.mpr ((normV_injective hv hab).ne he))).mpr
      (norm_secant hv u a b i j).symm
  rw [ht]
  exact K.div_mem (K.sub_mem hi.2 hj.2) (K.sub_mem hi.1 hj.1)

/-- If three lines from a target had the same slope, the three endpoints
would be collinear even when the target is one of the endpoints. -/
theorem secTime_concurrent (hv : Function.Injective v) (hij : i ≠ j)
    (h : secTime v u p i = secTime v u p j) :
    secTime v u i j = secTime v u p i := by
  apply (div_eq_iff (sub_ne_zero.mpr (hv.ne hij))).mpr
  have hj := secTime_eq hv u p j
  rw [← h] at hj
  linarith only [hj,secTime_eq hv u p i]

theorem Chart.from_triple (hv : Function.Injective v)
    (hi : Chart K v u a b i) (hj : Chart K v u a b j) (hk : Chart K v u a b k)
    (hij : i ≠ j) (hik : i ≠ k) (hne : secTime v u i j ≠ secTime v u i k)
    (hpi : secTime v u p i ∈ K) (hpj : secTime v u p j ∈ K)
    (hpk : secTime v u p k ∈ K) :
    Chart K v u a b p := by
  by_cases he : secTime v u p i = secTime v u p j
  · apply Chart.meet hv hi hk hpi hpk
    intro he'
    exact hne ((secTime_concurrent hv hij he).trans (secTime_concurrent hv hik he').symm)
  exact Chart.meet hv hi hj hpi hpj he

/-- This reduction uses just three of the anchors for each target. -/
theorem SecantFrame.secant {D : Set ℝ} (hv : Function.Injective v)
    (hf : SecantFrame v u D p q) (hD : D ⊆ (K : Set ℝ)) :
    secTime v u p q ∈ K := by
  obtain ⟨H,hmut,hgen,hp,hq⟩ := hf
  have hp₀ := hp
  obtain ⟨a,ha,b,hb,_,_,hab,_⟩ := hp₀
  have h₁ := Chart.left K v u a b
  have h₂ := Chart.right hv hab (hD (hmut b hb a ha hab.symm))
  have hall : ∀ i ∈ H, Chart K v u a b i := by
    intro i hi
    by_cases hia : i = a
    · exact hia.symm ▸ h₁
    by_cases hib : i = b
    · exact hib.symm ▸ h₂
    exact Chart.meet hv h₁ h₂ (hD (hmut i hi a ha hia))
      (hD (hmut i hi b hb hib)) (hgen i hi a ha b hb hia hib hab)
  have seen : ∀ r, SeesTriple v u D H r → Chart K v u a b r := by
    rintro r ⟨i,hi,j,hj,k,hk,hij,hik,hjk,hri,hrj,hrk⟩
    exact Chart.from_triple hv (hall i hi) (hall j hj) (hall k hk) hij hik
      (hgen i hi j hj k hk hij hik hjk) (hD hri) (hD hrj) (hD hrk)
  exact Chart.secant hv hab (seen p hp) (seen q hq)

theorem SecantFrame.triple {D : Set ℝ} (hf : SecantFrame v u D p q) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ secTime v u a b ≠ secTime v u a c ∧
      secTime v u c a ≠ secTime v u c b := by
  obtain ⟨_,_,hgen,hp,_⟩ := hf
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,_⟩ := hp
  exact ⟨a,b,c,hab,hac,hbc,hgen a ha b hb c hc hab hac hbc,
    hgen c hc a ha b hb hac.symm hbc.symm hab⟩

private theorem rebase_div (f : I → ℝ) (hv : Function.Injective v) (hab : a ≠ b)
    (p q i : I) :
    (f i - f p)/(v q - v p) =
      ((f i - f a)/(v b - v a) - (f p - f a)/(v b - v a)) /
      (normV v a b q - normV v a b p) := by
  unfold normV
  rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr (hv.ne hab.symm))]

/-- The anchor chart may be replaced by any chosen pair of distinct particles. -/
theorem Chart.rebase (hv : Function.Injective v) (hab : a ≠ b)
    (hp : Chart K v u a b p) (hq : Chart K v u a b q) (hi : Chart K v u a b i) :
    Chart K v u p q i := by
  constructor
  · unfold normV
    rw [rebase_div v hv hab p q i]
    exact K.div_mem (K.sub_mem hi.1 hp.1) (K.sub_mem hq.1 hp.1)
  · unfold normU
    rw [rebase_div u hv hab p q i]
    exact K.div_mem (K.sub_mem hi.2 hp.2) (K.sub_mem hq.1 hp.1)

theorem SecantFrame.chart_all {D : Set ℝ} (hv : Function.Injective v)
    (hf : SecantFrame v u D p q) (hall : ∀ i j, secTime v u i j ∈ K)
    (l m n : I) : Chart K v u l m n := by
  obtain ⟨a,b,c,hab,hac,_,h₁,h₂⟩ := hf.triple
  have ha := Chart.left K v u a b
  have hb := Chart.right hv hab (hall b a)
  have hc := Chart.meet hv ha hb (hall c a) (hall c b) h₂
  have h : ∀ i, Chart K v u a b i := fun i =>
    Chart.from_triple hv ha hb hc hab hac h₁ (hall i a) (hall i b) (hall i c)
  exact Chart.rebase hv hab (h l) (h m) (h n)

end Lift30
