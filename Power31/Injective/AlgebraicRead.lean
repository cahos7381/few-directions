/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildSlice

/-!
# A single sequence of physical readings avoiding all fixed algebraic ratios
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
variable {P : ℕ → Finset ℂ} {D : ℕ}
  {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {t i j k l : ℤ}

/-- The test list may increase along the choosing scale. -/
def scan (f : ℕ → ℝ) (m : ℕ) :=
  ((Finset.range m).image f).filter (fun a => a ≠ 0 ∧ a ≠ 1)

def checked (A : Finset ℂ) (f : ℕ → ℝ) (m : ℕ) :=
  (scan f m).biUnion (Rich.triples A)

theorem SlowLines.rare_scan (hl : SlowLines P D) (f : ℕ → ℝ) :
    Rare P (fun m n => checked (P n) f m) := by
  intro m q
  obtain ⟨b,hb,hb'⟩ := hl.bound
  let r := (scan f m).card
  filter_upwards [hb' (Rich.power ((r*q)^2))] with n hn
  rcases Nat.eq_zero_or_pos r with hr|hr
  · have he := card_eq_zero.mp hr
    simp [checked,he]
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ scan f m, (P n).card^2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
      exact (Rich.sparse_triples h₁ h₂ (hb n) hn).le
    _ = r*(P n).card^2 := by rw [sum_const,smul_eq_mul]

def NoAlgebraic (x : State B) (S : ℕ → Sheet B) (w : ℕ → Tail.Window) : Prop :=
  ∀ t i j : ℤ, (system B).Swap x t i j →
    ∀ a : ℝ, IsAlgebraic ℚ a → a ≠ 0 → a ≠ 1 →
      ∀ᶠ n in atTop, Rich.combine (1-a) a (bead S w n i,bead S w n j) ∉ (S n).points

theorem Reads.clean (h : Reads x S w) {f : ℕ → ℝ}
    (hf : {a : ℝ | IsAlgebraic ℚ a} = Set.range f)
    (he : ∀ n, w n ∉ excluded (S n).points n (checked (S n).points f n)) :
    NoAlgebraic x S w := by
  intro t i j hs a ha h₀ h₁
  obtain ⟨m,rfl⟩ := (show a ∈ Set.range f by rw [←hf]; exact ha)
  filter_upwards [h.mem i,h.mem j,h.skipPairs (A:=fun n => checked (S n).points f n) he hs,
    eventually_gt_atTop m] with n hi hj hn hm hh
  have ht : f m ∈ scan f n :=
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr hm),h₀,h₁⟩
  exact hn (mem_biUnion.mpr ⟨_,ht,mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hh⟩⟩)

variable {h : Boards P B} {φ : ℕ → ℕ} {ν : ProbabilityMeasure (State B)}

theorem countable_algebraic : {a : ℝ | IsAlgebraic ℚ a}.Countable := by
  let f (p : Polynomial ℚ) : Finset (ℕ × ℚ) := p.support.image fun n => (n,p.coeff n)
  have hinj : Injective f := by
    intro p q he
    have ha {p q : Polynomial ℚ} (h : f p = f q) {n : ℕ} (hn : p.coeff n ≠ 0) :
        p.coeff n = q.coeff n := by
      have hm : (n,p.coeff n) ∈ f q := by
        rw [←h]
        exact mem_image_of_mem (fun i => (i,p.coeff i)) (Polynomial.mem_support_iff.mpr hn)
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      have hn : i=n := congrArg Prod.fst hi
      subst i
      exact (congrArg Prod.snd hi).symm
    apply AddMonoidAlgebra.ext
    ext n
    by_cases h : p.coeff n = 0
    · by_cases h' : q.coeff n = 0
      · rw [h,h']
      exact (ha he.symm h').symm
    exact ha he h
  let := hinj.countable
  apply Set.Countable.mono _ (Set.countable_iUnion fun p : Polynomial ℚ =>
    (p.rootSet_finite ℝ).countable)
  rintro a ⟨p,hp,ha⟩
  exact Set.mem_iUnion.mpr ⟨p,Polynomial.mem_rootSet.mpr ⟨hp,ha⟩⟩

theorem Weak.algebraic_readback (e : Weak h φ ν) (hl : SlowLines P D) :
    ∀ᵐ x ∂(ν : Measure (State B)), (system B).Three x →
      ∃ (p : ℕ → ℕ) (w : ℕ → Tail.Window) (z u : ℤ → ℝ) (g : ℕ → ℝ),
        Tendsto p atTop atTop ∧ (∀ n, w n ∈ box (P (p n))) ∧
        PhysicalSample x (sheet h ∘ p) w z u g ∧ NoAlgebraic x (sheet h ∘ p) w := by
  obtain ⟨f,hf⟩ := countable_algebraic.exists_eq_range
    ⟨0,show IsAlgebraic ℚ (0:ℝ) from isAlgebraic_zero⟩
  filter_upwards [e.readback hl ((hl.rare_scan f).large h)] with x hx h₃
  obtain ⟨p,w,z,u,g,hp,hw,hs⟩ := hx h₃
  exact ⟨p,w,z,u,g,hp,fun n => (hw n).1,hs,hs.data.clean hf (fun n => (hw n).2)⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
