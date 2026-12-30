module

public import Lift30.Local.LocalBallGrowth

/-! # Many clock comparisons from the triangle inequality in the vertical coordinate -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.LocalTriangle
open Directions.LatticeGap

variable {E : Type*} [NormedField E] {V Y S : ℤ → E} {g : Tail.Grid ℤ}
  {M δ : ℝ} {i j k : ℤ} {n d : ℕ}

def joined (g : Tail.Grid ℤ) (J : Finset ℤ) (V : ℤ → E) (δ M : ℝ) (i j : ℤ) :=
  LocalEdge g J i j ∧ δ ≤ dist (V i) (V j) ∧ dist (V i) (V j) ≤ 2*M

def ratio (S : ℤ → E) (C : ℝ) (j k : ℤ) :=
  ‖S j‖ ≤ C*‖S k‖ ∧ ‖S k‖ ≤ C*‖S j‖

def equation (g : Tail.Grid ℤ) (V Y S : ℤ → E) :=
  ∀ i j, i ≠ j → Y i-Y j = (V i-V j)*S (g.hit i j)

variable {J : Finset ℤ}

theorem joined.bounds (h : joined g J V δ M i j) (he : equation g V Y S) :
    δ * ‖S (g.hit i j)‖ ≤ dist (Y j) (Y i) ∧ dist (Y j) (Y i) ≤ 2*M * ‖S (g.hit i j)‖ := by
  rw [dist_comm,dist_eq_norm,he _ _ h.1.1,norm_mul,← dist_eq_norm]
  exact ⟨mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg _)⟩

theorem joined.compare (h₁ : joined g J V δ M i j) (h₂ : joined g J V δ M i k)
    (hδ : 0 < δ) (he : equation g V Y S) (hc : dist (Y j) (Y i) ≤ 2*dist (Y k) (Y i)) :
    ‖S (g.hit i j)‖ ≤ 4*M/δ*‖S (g.hit i k)‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith only [(h₁.bounds he).1,(h₂.bounds he).2,hc]

theorem clock_count {B : ℤ → Finset ℤ} (h : Neighbors g n d B)
    {I : Finset ℤ} (hi : I ⊆ ranks n) (hf : 16*((ranks n).card-I.card) ≤ (ranks n).card)
    (hb : ∀ i ∈ I, ‖V i‖ ≤ M)
    (hc : ∀ i ∈ I, 16*(closeMarks V δ n i).card ≤ (ranks n).card)
    (hδ : 0 < δ) (he : equation g V Y S) :
    n^3 ≤ 3 * (records I (Tail.axis (d*n)) (fun _ => ratio S (4*M/δ))).card := by
  refine (h.dense_aux hf hc).count g Y (joined g (Tail.axis (d*n)) V δ M) ?_
    (fun _ _ hx => hx.1) ?_
  · intro i ha j hb' hnot
    have hn := not_or.mp (mt Finset.mem_union.mpr hnot)
    have hx := h.edge i (hi ha) j (hi hb') hn.1
    have hl : δ ≤ dist (V j) (V i) :=
      le_of_not_gt fun hs => hn.2 (mem_filter.mpr ⟨hi hb',hs⟩)
    have hu := (dist_le_norm_add_norm (V j) (V i)).trans
      ((add_le_add (hb j hb') (hb i ha)).trans_eq (two_mul M).symm)
    exact ⟨⟨hx.1,by rwa [dist_comm],by rwa [dist_comm]⟩,hx.2,hl,hu⟩
  intro i j k hj hk hl
  exact ⟨hj.compare hk hδ he hl.1,hk.compare hj hδ he hl.2⟩

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {v u τ : ℤ → ℝ} {η : ProbabilityMeasure (ℝ × E)}

theorem many_clock_pairs (hp : Tail.RankInput g v u τ)
    (hl : Tendsto (rankLaw (fun i => (v i,V i))) atTop (𝓝 η))
    (hv : ∀ y : E, ∀ᵐ p ∂(η : Measure (ℝ × E)), p.2 ≠ y)
    (he : equation g V Y S) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n in atTop, ∃ I ⊆ ranks n,
      n^3 ≤ 3 * (records I (Tail.axis (d*n)) (fun _ => ratio S C)).card := by
  obtain ⟨d,_,h₁⟩ := neighbors hp
  obtain ⟨M,δ,hm,hδ,h₂⟩ := bounded_marks hl hv
  refine ⟨d,4*M/δ,by positivity,?_⟩
  filter_upwards [h₁,h₂] with n hn hz
  obtain ⟨B,hB⟩ := hn
  obtain ⟨I,hI,hf,hb,hc⟩ := hz
  exact ⟨I,hI,clock_count hB hI hf hb hc hδ he⟩

end Directions.BandGap.Lift.LocalTriangle
