module

public import Directions.Reduction.UngarShrink
public import Directions.Reduction.OccupancyWeighted

/-!
# An outside label sees distinct directions to the whole block
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem sep.outside (hp : sep P) (hn : ¬Collinear ℝ (P : Set ℂ)) (he : Edge P i x y) :
    ∃ z∈P, x ≠ z ∧ tick P x z ≠ i := by
  obtain ⟨z,hz⟩ := Occupancy.off_line hn he.fst he.ne
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  have hxz : x ≠ z := fun h => ht (by simp [←h,turn,det])
  refine ⟨z,hz,hxz,fun h => ht ?_⟩
  have hf : Edge P i x z := ⟨he.fst,hz,hxz,h⟩
  exact (code_eq_iff_det (sub_ne_zero.mpr he.ne.symm) (sub_ne_zero.mpr hxz.symm)).mp
    (by rw [←hp.code_at he,←hp.code_at hf,he.same hf])

theorem sep.line_bound (hp : sep P) (hn : ¬Collinear ℝ (P : Set ℂ))
    (ha : A ⊆ P) (he : ∀ x∈A, ∀ y∈A, x ≠ y → Edge P i x y) (hc : 2 ≤ A.card) :
    A.card+1 ≤ (slopeSet P).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
  obtain ⟨z,hz,hxz,ht⟩ := hp.outside hn (he _ hx _ hy hxy)
  have hza : z ∉ A := fun h => ht (he x hx z h hxz).at_tick
  have h₁ (a : ℂ) (ha' : a∈A) : Edge P (tick P z a) z a :=
    ⟨hz,ha ha',fun h => hza (h.symm ▸ ha'),rfl⟩
  have h₂ (a : ℂ) (ha' : a∈A) : tick P z a ≠ i := by
    intro h
    have hf : Edge P i z a := h ▸ h₁ a ha'
    rcases eq_or_ne x a with rfl|hne
    · exact ht hf.flip.at_tick
    exact ht (hp.join (he a ha' x hx hne.symm) hf.flip hxz).at_tick
  have hi : Set.InjOn (tick P z) (A : Set ℂ) := by
    intro a hA b hB hh
    by_contra hab
    have h' : Edge P (tick P z a) z b := hh.symm ▸ h₁ b hB
    exact h₂ a hA ((hp.join (h₁ a hA) h' hab).index (he a hA b hB hab))
  have hno : i ∉ A.image (tick P z) := by
    intro hu
    obtain ⟨a,ha',hu⟩ := mem_image.mp hu
    exact h₂ a ha' hu
  have hs : insert i (A.image (tick P z)) ⊆ range (slopeSet P).card :=
    insert_subset (mem_range.mpr (he _ hx _ hy hxy).bound)
      (image_subset_iff.mpr fun a ha' => mem_range.mpr (h₁ a ha').bound)
  have := card_le_card hs
  rwa [card_insert_of_notMem hno,card_image_of_injOn hi,card_range] at this

theorem Band.size (hb : Band P h f i k) (hp : sep P) (hh : P.card = 2*h)
    (hn : ¬Collinear ℝ (P : Set ℂ)) (hf : Board P f) : 2*k ≤ (slopeSet P).card := by
  by_cases hk : k=0
  · omega
  have hle := hb.le
  let A := P.filter fun x => h-k ≤ f x ∧ f x < h+k
  have hc : A.card = 2*k := (hf.interval (by omega : h+k ≤ P.card)).trans (by omega)
  have he (x : ℂ) (hx : x∈A) : near h k (f x) := by
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    unfold near
    omega
  have ht := hp.line_bound (i:=i) hn (show A ⊆ P from filter_subset ..)
    (fun x hx y hy hn' => hb.edge (mem_filter.mp hx).1 (mem_filter.mp hy).1 hn'
      (he x hx) (he y hy)) (by omega)
  omega

theorem sep.cap (hp : sep P) (hh : P.card = 2*h) (hn : ¬Collinear ℝ (P : Set ℂ)) (i : ℕ) :
    2*amount P h i ≤ (slopeSet P).card :=
  ((hp.shift i).large hp hh le_rfl).size hp hh hn (hp.board i)

end Ungar

end Directions
