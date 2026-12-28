module

public import Directions.Conic.WireBlockModel

/-!
# Two window lengths and a local hypothesis on selected directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
variable {P : Finset ℂ} {n m k : ℕ}

/-- An arbitrary planar set in general position with at most n+k directions
in this range embeds in an affine regular polygon of its actual direction count. -/
theorem jamison_two_scales (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 2*10^14*(k+1)≤P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card :=
  Wiring.Local.polygon hg hm hk

theorem jamison_two_scales_iff (hk : 2*10^14*(k+1)≤P.card) :
    General P ∧ (lines P).card=P.card+k ↔
    ∃ F : PlaneMap, P.image F ⊆ roots (P.card+k) := by
  constructor
  · rintro ⟨hg,hm⟩
    rw [←hm]
    exact jamison_two_scales hg hm.le hk
  rintro ⟨F,hF⟩
  obtain ⟨hg,hm,-⟩ := Wiring.dense_polygon (by omega) (by omega) hF
  exact ⟨hg,hm⟩

theorem jamison_two_scales_convex (hg : General P) (hm : (lines P).card≤P.card+k)
    (hk : 2*10^14*(k+1)≤P.card) : ∀ p∈P, Vertex P p := by
  obtain ⟨F,hF⟩ := jamison_two_scales hg hm hk
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1<P.card by omega)
  have he : 0<(lines P).card := card_pos.mpr
    ⟨_,mem_image_of_mem _ (show (p,q)∈P.offDiag from mem_offDiag.mpr ⟨hp,hq,hpq⟩)⟩
  exact (Wiring.dense_polygon he (by omega) hF).2.2

/-- All geometry and all parameters here use only Mathlib definitions. -/
theorem jamison_two_scales_statement (hn : P.card=n) (hk : 2*10^14*(k+1)≤n) :
    ((∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
       ¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = n+k) ↔
      ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x∈P, F x ^ (n+k) = 1 := by
  subst n
  have hm : 0<P.card+k := by omega
  rw [lines_as_set,Set.ncard_coe_finset]
  simpa only [General,image_subset_iff,mem_roots hm] using jamison_two_scales_iff (P:=P) (k:=k) hk

/-- Multiplicative form with a fixed absolute positive tolerance. -/
theorem jamison_fixed_ratio (hg : General P) (hn : 4*10^14≤P.card)
    (hm : 4*10^14*(lines P).card≤(4*10^14+1)*P.card) :
    ∃ F : PlaneMap, P.image F ⊆ roots (lines P).card :=
  jamison_two_scales (k:=(lines P).card-P.card) hg (by omega) (by omega)

/-- Multiplicative form in Mathlib vocabulary, allowing a direction count
specified directly without a nonnegative excess parameter. -/
theorem jamison_fixed_ratio_statement (hn : 4*10^14≤P.card) (hp : 0<m)
    (hm : 4*10^14*m≤(4*10^14+1)*P.card) :
    ((∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
       ¬Collinear ℝ ({x, y, z} : Set ℂ)) ∧
      {L : Submodule ℝ ℂ | ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
        L = Submodule.span ℝ ({x-y} : Set ℂ)}.ncard = m) ↔
      ∃ F : ℂ ≃ᵃ[ℝ] ℂ, ∀ x∈P, F x ^ m = 1 := by
  rw [lines_as_set,Set.ncard_coe_finset]
  suffices General P ∧ (lines P).card=m ↔
      ∃ F : PlaneMap, P.image F ⊆ roots m by
    simpa only [General,image_subset_iff,mem_roots hp] using this
  constructor
  · rintro ⟨hg,rfl⟩
    exact jamison_fixed_ratio hg hn hm
  rintro ⟨F,hF⟩
  obtain ⟨hg,he,_⟩ := Wiring.dense_polygon hp (by omega) hF
  exact ⟨hg,he⟩

open Wiring Wiring.Local
variable {I : Finset ℕ} {W D : ℕ}

/-- No bound on the total number of directions. Start times in I need
not be consecutive. Each column is tested in the order of real slopes. -/
theorem direction_blocks (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hn : 0<P.card) (hw : 0<W) (hi : 99*P.card≤100*W*I.card)
    (hq : Blocks P I W) : ∃ X⊆P, OnConic X ∧ 2*P.card<3*W*X.card := by
  obtain ⟨X,hx,hl⟩ := block_extract ⟨hg,hs⟩ hw hn hi hq
  exact ⟨X,hx.sub,hx.conic,hl⟩

/-- In a linear direction budget the number of exceptions is bounded
independently of the density of starting times. -/
theorem direction_blocks_conic (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hw : 0<W) (hd : 2≤D) (hn : 10^10*W^8*D^7≤P.card)
    (hm : (lines P).card≤D*P.card) (hi : 99*P.card≤100*W*I.card)
    (hq : Blocks P I W) :
    ∃ X⊆P, OnConic X ∧ P.card≤X.card+2*(D-1) ∧
      ∀ Y⊆P, OnConic Y → 2*D+2<Y.card → Y⊆X := by
  obtain ⟨X,hx,he⟩ := block_sharp ⟨hg,hs⟩ hw hd hn hm hi hq
  obtain ⟨A,ha,hc,h₀,h⟩ := LinearBound.dominant hg hx.sub hx.conic he
  exact ⟨A,ha,hc,by have := card_le_card h₀;omega,fun _ hy hh hl => h _ hy hh (by omega)⟩

/-- Sharp in both parities, even when the prescribed set is an initial interval. -/
theorem direction_blocks_sharp (hd : 2≤D) (hn : 10^15*D≤n) :
    ∃ P A : Finset ℂ, P.card=n ∧ General P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card+D^2=D*n+1+D*(n%2) ∧ (lines P).card≤D*n ∧
      99*n≤100*first n D ∧ Blocks P (range (first n D)) 1 ∧
      A⊆P ∧ A.card+2*(D-1)=n ∧ OnConic A ∧
      ∀ Y⊆P, A.card≤Y.card → OnConic Y → Y=A := by
  obtain ⟨P,A,c,he,hm,hi,hq⟩ := Local.model hd hn
  exact ⟨P,A,c.size,c.reg.gen,c.reg.sep,he,hm,hi,hq,c.sub,c.gap,c.conic,c.maximal⟩

theorem jamison_blocks (hg : General P) (hs : Set.InjOn Complex.re ↑P)
    (hw : 0<W) (hn : 10^10*W^8*2^7≤P.card)
    (hm : 2*(lines P).card+3<3*P.card) (hi : 99*P.card≤100*W*I.card)
    (hq : Blocks P I W) : ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  have hl := Nat.one_le_pow 8 W hw
  obtain ⟨A,ha,hc,he,-⟩ := direction_blocks_conic hg hs hw (by decide) hn (by omega) hi hq
  apply polygon_of_ellipse hg _ (by omega) hm
  apply Corners.conic_rigid hg ha (by omega) hc (by omega)
  nlinarith [show P.card≤3*(2*A.card-(lines P).card) by omega]

end Directions
