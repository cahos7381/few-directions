module

public import Directions.Occupancy.SmallAxis
public import Directions.Occupancy.ParaSharp
public import Directions.Occupancy.HyperSharp

/-!
# The common counting argument for parabolas and hyperbolas
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Strips

open Grid
open scoped Pointwise

variable {P A : Finset ℂ} {p : ℂ} {U : Finset ℝ}

/-- Plünnecke–Petridis with the output set consisting of actual real parameters. -/
theorem product_axis {k : ℕ} (hu : ∀ u ∈ U, u ≠ 0) (ha : U.Nonempty)
    (hk : (U*U).card^2 ≤ k*U.card^2) :
    ∃ B ⊆ U, B.Nonempty ∧ (B*(U*U)).card ≤ k*B.card := by
  let f (x : ↥U) := Units.mk0 x.val (hu _ x.property)
  let T := univ.image f
  have he : T.image (Units.coeHom ℝ) = U := by
    ext x
    rw [show T = univ.image f from rfl,image_image,mem_image]
    exact ⟨fun ⟨y,_,he⟩ => (show y.val = x from he) ▸ y.property,
      fun hx => ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
  have hi : Function.Injective (Units.coeHom ℝ) := Units.val_injective
  rw [←he,←image_mul,card_image_of_injective _ hi,card_image_of_injective _ hi] at hk
  have ht : T.Nonempty := Nonempty.of_image (he.symm ▸ ha :
    (T.image (Units.coeHom ℝ)).Nonempty)
  obtain ⟨B,hb,hb',hc⟩ := small_axis ht hk
  rw [←he]
  refine ⟨B.image (Units.coeHom ℝ),image_mono _ hb,hb'.image _,?_⟩
  rwa [←image_mul,←image_mul,card_image_of_injective _ hi,card_image_of_injective _ hi]

theorem open_family {k : ℕ} {T : Finset ℂ}
    (hk : ∀ m, m ≤ (codes A).card + A.card → m^2 ≤ k*A.card^2)
    (hT : T ⊆ A) (hf : ∀ x ∈ T, fan p x ∈ codes A)
    (hi : Set.InjOn re ↑A) (g : ℂ → ℝ) (hg' : Set.InjOn g ↑A)
    (op : ℝ → ℝ → ℝ) (F : ℂ → ℝ) (D : Finset ℝ)
    (hch : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → F (code (x-y)) = op x.re y.re)
    (hd' : ∀ d ∈ D, ∃ x ∈ A, ∃ y ∈ A, op x.re y.re = d)
    (hsub : ∀ d ∈ codes A, F d ∈ D)
    (hinj : ∀ u ∈ A, Function.Injective (op u.re))
    (hB : D.card^2 ≤ k*(A.image re).card^2 →
      ∃ B ⊆ A.image re, B.Nonempty ∧ ∃ Y : Finset ℝ, Y.card ≤ k*B.card ∧
        ∀ v ∈ B, ∀ d ∈ D, op v d ∈ Y)
    (R : Pt → Pt → Prop)
    (hr : ∀ t ∈ A, g t ≠ g p → fan p t ∈ codes A →
      ∀ u ∈ A, ∀ v ∈ A, R (u.re,v.re) (op u.re t.re,op v.re (F (fan p t))))
    (hc : ∀ i : Pt, ∀ S : Finset Pt, (∀ a ∈ S, R i a) → Curve S Prod.fst Prod.snd)
    (hpair : TwoPerPair R (A.image re ×ˢ A.image re)) :
    ∃ B : Finset ℝ, 0 < B.card ∧ B.card ≤ A.card ∧
      ∃ Y : Finset ℝ, Y.card ≤ k*B.card ∧ ∃ r, T.card ≤ r+2 ∧
        Family (A.image re ×ˢ B) R ((codes A).image F) Y r := by
  have hU : (A.image re).card = A.card := card_image_of_injOn hi
  let X := (codes A).image F
  have hD : D.card^2 ≤ k*(A.image re).card^2 := by
    have he : D ⊆ X ∪ A.image (fun x => op x.re x.re) := by
      intro d hd
      obtain ⟨x,hx,y,hy,rfl⟩ := hd' _ hd
      by_cases h : x = y
      · subst y; exact mem_union_right _ (mem_image_of_mem (fun x => op x.re x.re) hx)
      exact mem_union_left _ (mem_image.mpr ⟨_,code_sub_mem hx hy h,hch x hx y hy h⟩)
    have ht := (card_le_card he).trans ((card_union_le ..).trans
      (Nat.add_le_add (le_refl _) card_image_le))
    rw [hU]
    exact hk _ (ht.trans (Nat.add_le_add card_image_le (le_refl _)))
  obtain ⟨B,hb,hb',Y,hy,hmul⟩ := hB hD
  obtain ⟨W,hw,hc',hg₁⟩ := avoid_value (hg'.mono (coe_subset.mpr hT)) (g p)
  let r := W.card-1
  have hF : Family (A.image re ×ˢ B) R X Y r := by
    refine ⟨?_,fun _ _ _ h => hc _ _ h,fun a b hn J hJ h =>
      hpair a b hn J (hJ.trans (product_subset_product (Subset.refl _) hb)) h⟩
    intro i hi'
    obtain ⟨x,y⟩ := i
    obtain ⟨hx',hy'⟩ := mem_product.mp hi'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hb hy')
    have hsize : r ≤ (W.erase u).card := by
      unfold r;rw [card_erase_eq_ite];split <;> omega
    have hs : W.erase u ⊆ A := (erase_subset ..).trans (hw.trans hT)
    apply hits_of_injection (f := fun t => (op u.re t.re,op v.re (F (fan p t)))) hsize
    · intro t ht'
      have hne := (mem_erase.mp ht').1.symm
      exact mem_product.mpr ⟨mem_image.mpr ⟨_,code_sub_mem hu (hs ht') hne,
        hch u hu t (hs ht') hne⟩,hmul _ hy' _ (hsub _ (hf _ (hw (mem_erase.mp ht').2)))⟩
    · intro t ht'
      have htw := (mem_erase.mp ht').2
      exact hr t (hs ht') (hg₁ _ htw) (hf _ (hw htw)) u hu v hv
    intro a ha b hb he
    exact hi (hs ha) (hs hb) (hinj _ hu (congrArg Prod.fst he))
  exact ⟨B,card_pos.mpr hb',by rw [←hU];exact card_le_card hb,
    Y,hy,r,by unfold r;omega,hF⟩

theorem unbounded (hg : General P) (hs : A ⊆ P)
    (hn : 55000 ≤ A.card) (hm : 1000*(codes P).card ≤ 2174*A.card)
    (hp : p ∈ P) (hpa : p ∉ A) (hd : 2*A.card ≤ (codes A).card+4)
    (hi : Set.InjOn re ↑A) (g : ℂ → ℝ) (hg' : Set.InjOn g ↑A)
    (op : ℝ → ℝ → ℝ) (F : ℂ → ℝ) (D : Finset ℝ)
    (hch : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → F (code (x-y)) = op x.re y.re)
    (hd' : ∀ d ∈ D, ∃ x ∈ A, ∃ y ∈ A, op x.re y.re = d)
    (hsub : ∀ d ∈ codes A, F d ∈ D)
    (hinj : ∀ u ∈ A, Function.Injective (op u.re))
    (hB : D.card^2 ≤ 11*(A.image re).card^2 →
      ∃ B ⊆ A.image re, B.Nonempty ∧ ∃ Y : Finset ℝ, Y.card ≤ 11*B.card ∧
        ∀ v ∈ B, ∀ d ∈ D, op v d ∈ Y)
    (R : Pt → Pt → Prop)
    (hr : ∀ t ∈ A, g t ≠ g p → fan p t ∈ codes A →
      ∀ u ∈ A, ∀ v ∈ A, R (u.re,v.re) (op u.re t.re,op v.re (F (fan p t))))
    (hc : ∀ i : Pt, ∀ S : Finset Pt, (∀ a ∈ S, R i a) → Curve S Prod.fst Prod.snd)
    (hpair : TwoPerPair R (A.image re ×ˢ A.image re)) : False := by
  have hU : (A.image re).card = A.card := card_image_of_injOn hi
  have hl := card_le_card (codes_mono hs)
  have hx : 1000*((codes A).image F).card ≤ 2174*A.card := by
    have h : ((codes A).image F).card ≤ (codes A).card := card_image_le
    omega
  have hk (m) (he : m ≤ (codes A).card + A.card) : m^2 ≤ 11*A.card^2 := by
    have := Nat.pow_le_pow_left (show 1000*m ≤ 3174*A.card by omega) 2
    rw [mul_pow,mul_pow] at this
    omega
  obtain ⟨T,hT,ht,hf⟩ := hg.fan_overlap hp hs hpa
  obtain ⟨B,hb,hb',Y,hy,r,hT',hF⟩ := open_family hk hT hf hi g hg' op F D hch hd' hsub
    hinj hB R hr hc hpair
  exact hF.high (by rw [card_product,hU]) hn hb hb' hx hy (by omega)

end Strips

end Directions
