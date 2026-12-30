module

public import Lift30.Background.Structure.BloomPoint

/-!
# Turning a free pair into continuum many affine classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

def Escapes (P : Finset ℂ) := ∀ N, 0<N → ¬FitsOrder P N

def classes (n m : ℕ) := {C : Set (Finset ℂ) |
  ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ (lines P).card=m ∧ affineClass P=C}

def outside (n m : ℕ) := {C : Set (Finset ℂ) |
  ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ (lines P).card=m ∧ Escapes P ∧ affineClass P=C}

theorem outside_sub : outside n m⊆classes n m := by
  rintro _ ⟨P,hp,he,hm,-,rfl⟩
  exact ⟨P,hp,he,hm,rfl⟩

theorem upper (n m : ℕ) : Cardinal.mk (classes n m)≤𝔠 := by
  have hs : classes n m ⊆ Set.range affineClass := by
    rintro _ ⟨P,_,_,_,rfl⟩
    exact ⟨P,rfl⟩
  exact (mk_le_mk_of_subset hs).trans (mk_range_le.trans
    (by rw [mk_finset_of_infinite,mk_complex]))

structure Anchored (S : Finset ℂ) (g : ℂ) (n m : ℕ) : Prop where
  unit : UnitSet S
  one : 1∈S
  other : g∈S
  size : S.card=n
  count : (lines S).card=m

theorem Anchored.ellipse (f : Anchored S g n m) : OnEllipse S :=
  ⟨AffineEquiv.refl ℝ ℂ, f.unit⟩

theorem Anchored.out (f : Anchored S g n m) (hn : 5≤n) (hg : Free g) :
    affineClass S∈outside n m := by
  refine ⟨S,f.size,f.ellipse,f.count,?_,rfl⟩
  rintro N hN ⟨L,hL⟩
  exact hg.2 N hN (normalized_power hN (by rw [f.size];omega) f.unit f.one f.other hL)

def ratios (P : Finset ℂ) := P/P ∪ (P/P).image (conj : ℂ → ℂ)

theorem Anchored.ratio (f : Anchored S g n m) (hn : 5≤n)
    (hp : UnitSet P) (he : affineClass S=affineClass P) : g∈ratios P := by
  obtain ⟨L,hL⟩ := affineClass_eq_iff.mp he
  have hh (z) (hz : z∈S) : L z∈P := hL.subset (mem_image_of_mem _ hz)
  have hu (z) (hz : z∈S) : ‖L z‖=1 := hp _ (hh _ hz)
  have hc : 5≤S.card := by rw [f.size];omega
  have h₀ := fixed_centre L hc f.unit hu
  have hne := unit_ne (hu _ f.one)
  have hr := div_mem_div (hh _ f.other) (hh _ f.one)
  rcases Symmetry.orthogonal L h₀ hc f.unit hu with he|he
  · have hv : L g=L 1*g :=
      (congrArg (fun T : PlaneMap => T g) he).trans (Symmetry.rotation_apply hne _)
    rw [hv,mul_div_cancel_left₀ _ hne] at hr
    exact mem_union_left _ hr
  have hv : L g=L 1*conj g :=
    (congrArg (fun T : PlaneMap => T g) he).trans (Symmetry.reflection_apply hne _)
  rw [hv,mul_div_cancel_left₀ _ hne] at hr
  exact mem_union_right _ (mem_image.mpr ⟨_,hr,starRingEnd_self_apply _⟩)

def Family (n m : ℕ) := ∃ B : Finset ℂ, ∀ g : ℂ, Free g → g∉B → ∃ S, Anchored S g n m

theorem Family.many (f : Family n m) (hn : 5≤n) :
    Cardinal.mk (outside n m)=𝔠 ∧ Cardinal.mk (classes n m)=𝔠 := by
  obtain ⟨B,hB⟩ := f
  let G := {g : ℂ | Free g ∧ g∉B}
  choose S hS using fun g : G => hB g g.property.1 g.property.2
  let c : G → outside n m := fun g => ⟨_,(hS g).out hn g.property.1⟩
  have hf (C : outside n m) : Cardinal.mk (c ⁻¹' {C}) ≤ ℵ₀ := by
    obtain ⟨P,-,he,-,-,hc⟩ := C.property
    obtain ⟨F,hF⟩ := he
    have hu : UnitSet (P.image F) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hF x hx
    have hh (g : c ⁻¹' {C}) : (g.val : ℂ)∈ratios (P.image F) := by
      apply (hS g.val).ratio hn hu
      rw [affineClass_image,hc]
      exact congrArg Subtype.val (show c g.val=C from g.property)
    have ht : Finite ↥(c ⁻¹' {C}) := Finite.of_injective
      (fun g => (⟨_,hh g⟩ : ratios (P.image F))) (fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (fun r : ratios (P.image F) => (r:ℂ)) h)))
    exact (mk_lt_aleph0 _).le
  have ha : 𝔠≤Cardinal.mk (outside n m) := by
    by_contra! h
    have hv := mk_le_mk_mul_of_mk_preimage_le c hf
    rw [show Cardinal.mk G=𝔠 from free_size B] at hv
    exact (mul_lt_of_lt aleph0_lt_continuum.le h aleph0_lt_continuum).not_ge hv
  have ht := mk_le_mk_of_subset (outside_sub (n:=n) (m:=m))
  exact ⟨le_antisymm (ht.trans (upper n m)) ha,le_antisymm (upper n m) (ha.trans ht)⟩

end Turn.Moduli

end Directions
