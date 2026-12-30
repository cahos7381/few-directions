module

public import Addenda.Asymptotics.Burst29Palette

/-!
# A partner bounds the number of nearby observations

Neither a positive minimum slope gap nor any bound on consecutive ratios
is assumed. The density bound is centered only at the marked edge.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors

namespace Directions.BandGap.Escape28.Clock.Burst

open scoped Classical

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {e f : ℂ × ℂ} {x y z : ℂ}
    {μ d : ℝ} {B D H A L R T k q n M K i j : ℕ}

/-- A single test radius suffices for a single fan. -/
def CountAt (S : Finset ℝ) (A : ℕ) (μ d : ℝ) (R : ℕ) : Prop :=
  ∀ e ∈ S, |μ*(e-d)| ≤ R →
    rank S e ≤ rank S d+A*(R+1) ∧ rank S d ≤ rank S e+A*(R+1)

def cap (A : ℕ) := 2*(A*(1+1))+1

def vicinity (B : ℕ) (μ d : ℝ) (x y : ℂ) : Prop :=
  |y.re-x.re| ≤ τ B ∧ |readout μ d y-readout μ d x| ≤ τ B

theorem fan {U : Finset ℂ} (hp : Wiring.Regular P)
    (R : ℕ) (hw : CountAt (slopeSet P) A μ d R) (hz : z ∈ P) (ha : U ⊆ P)
    (hs : ∀ x ∈ U, x.re ≠ z.re ∧
      |readout μ d x-readout μ d z| ≤ (R:ℝ)*|x.re-z.re|) :
    U.card ≤ 2*(A*(R+1))+1 := by
  let r := rank (slopeSet P) d
  let f (x : ℂ) := tick P z x
  have hu (x) (hx : x ∈ U) : f x + A*(R+1) ∈ Icc r (r+2*(A*(R+1))) := by
    obtain ⟨hne,he⟩ := hs x hx
    rw [readout_sub hne,slope_symm,abs_mul] at he
    have hm : |μ*(slope z x-d)| ≤ R :=
      le_of_mul_le_mul_right he (abs_pos.mpr (sub_ne_zero.mpr hne))
    have ht := hw _ (Wiring.Edge.mem (i := f x)
      ⟨hz,ha hx,ne_of_apply_ne _ hne.symm,rfl⟩) hm
    change f x ≤ r+A*(R+1) ∧ r ≤ f x+A*(R+1) at ht
    exact mem_Icc.mpr ⟨ht.2,by omega⟩
  have hv : Set.InjOn (fun x => f x+A*(R+1)) ↑U := by
    intro x hx y hy he
    exact hp.unique (i := f y)
      ⟨hz,ha hx,ne_of_apply_ne _ (hs x hx).1.symm,Nat.add_right_cancel he⟩
      ⟨hz,ha hy,ne_of_apply_ne _ (hs y hy).1.symm,rfl⟩
  apply (card_le_card_of_injOn (fun x => f x+A*(R+1)) hu hv).trans
  rw [Nat.card_Icc]
  omega

theorem near_cap (hp : Wiring.Regular P) (hb : 0 < B) (he : Long P B e)
    (hw : CountAt (slopeSet P) A μ (angle e) 1) {U : Finset ℂ}
    (hu : U ⊆ P) (hs : ∀ x ∈ U, vicinity B μ (angle e) e.1 x) :
    U.card ≤ cap A := by
  apply fan hp 1 hw he.snd hu
  intro x hx
  obtain ⟨hx',hu'⟩ := hs x hx
  have ht := tau_pos hb
  have hg : 3*τ B ≤ e.2.re-x.re := by linarith only [he.span,(abs_le.mp hx').2]
  have hv : x.re < e.2.re := by linarith only [ht,hg]
  refine ⟨hv.ne,?_⟩
  rw [← he.same μ,Nat.cast_one,one_mul]
  exact hu'.trans (by linarith only [neg_le_abs (x.re-e.2.re),hg,ht])

def Within (P : Finset ℂ) (L T : ℕ) (μ d : ℝ) :=
  ∀ t ∈ slopeSet P, rank (slopeSet P) t ≤ rank (slopeSet P) d+L →
    rank (slopeSet P) d ≤ rank (slopeSet P) t+L → |μ*(t-d)| ≤ T

theorem during (he : During P i j e) (hf : During P i j f) (hl : j ≤ i+L)
    (hw : Within P L T μ (angle e)) (h : angle f ∈ slopeSet P) :
    |μ*(angle f-angle e)| ≤ T := by
  have h₁ : i ≤ rank (slopeSet P) (angle e) ∧ rank (slopeSet P) (angle e) < j := he
  have h₂ : i ≤ rank (slopeSet P) (angle f) ∧ rank (slopeSet P) (angle f) < j := hf
  exact hw _ h (by omega) (by omega)

def conflict (P : Finset ℂ) (B T i j : ℕ) (x y : ℂ) : Prop :=
  |y.re-x.re| ≤ 4*width B T ∧ i ≤ tick P x y ∧ tick P x y < j

theorem close (hp : Wiring.Regular P) (hb : 0 < B) (hl : j ≤ i+L)
    (he : Long P B e) (hy : y ∈ P) (hw : Within P L T μ (angle e))
    (ha : During P i j e) (hr : conflict P B T i j e.1 y) :
    vicinity B μ (angle e) e.1 y := by
  obtain ⟨hv,hg⟩ := hr
  obtain ⟨h₁,h₂⟩ := width_small hb T
  refine ⟨hv.trans h₁,?_⟩
  by_cases hy' : y = e.1
  · rw [hy',sub_self,abs_zero]
    exact (tau_pos hb).le
  have hm := hp.re_ne hy he.fst hy'
  have hs : slope y e.1 ∈ slopeSet P :=
    Wiring.Edge.mem (i := tick P y e.1) ⟨hy,he.fst,hy',rfl⟩
  have hd : During P i j (y,e.1) := by
    unfold During
    dsimp
    rw [tick_symm]
    exact hg
  have ht := during ha hd hl hw hs
  change |μ*(slope y e.1-angle e)| ≤ (T:ℝ) at ht
  rw [readout_sub hm,abs_mul]
  exact (mul_le_mul ht hv (abs_nonneg _) (Nat.cast_nonneg _)).trans h₂

theorem separated_row (hp : Wiring.Regular P) (hb : 0 < B)
    (hw : Density (slopeSet P) A μ d) (he : ∀ e ∈ E, Long P B e)
    (ha : ∀ e ∈ E, angle e = d) :
    ∃ F ⊆ E, E.card ≤ (cap A+1)*F.card ∧ ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      τ B ≤ |e.1.re-f.1.re|+|readout μ d e.1-readout μ d f.1| := by
  let R (e f : ℂ × ℂ) := vicinity B μ d e.1 f.1
  have hs (e f) : R e f → R f e := by
    unfold R vicinity
    rw [abs_sub_comm f.1.re,abs_sub_comm (readout μ d f.1)]
    exact id
  have h (e) (hx : e ∈ E) : (E.filter (R e)).card ≤ cap A := by
    have hi := first_injective (E:=E) (i:=rank (slopeSet P) d) hp
      (fun f hf => (he f hf).mem) (fun f hf => congrArg _ (ha f hf))
    rw [← card_image_of_injOn (hi.mono (coe_subset.mpr (filter_subset (R e) E)))]
    have hh := hw
    rw [← ha e hx] at hh
    apply near_cap hp hb (he e hx) (hh 1)
    · exact image_subset_iff.mpr fun f hf => (he f (mem_filter.mp hf).1).fst
    intro y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    rw [ha e hx]
    exact (mem_filter.mp hf).2
  obtain ⟨F,hF,hc,hf⟩ := separate R hs h
  refine ⟨F,hF,hc,?_⟩
  intro e h₁ f h₂ hne
  by_contra! ht
  apply hf f h₂ e h₁ hne.symm
  exact ⟨by linarith only [ht,abs_nonneg (readout μ d e.1-readout μ d f.1)],
    by linarith only [ht,abs_nonneg (e.1.re-f.1.re)]⟩

end Directions.BandGap.Escape28.Clock.Burst
