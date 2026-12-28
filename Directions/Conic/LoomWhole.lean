module

public import Directions.Conic.LoomReverse
public import Directions.Conic.LoomSlabs

/-!
A large complete rectangle controls even rows omitted from the
initial selection. Three applications of the directional observation
inequality are enough, with different fixed aspect ratios.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Views.Spread
variable {P A B X V U T : Finset ℂ} {i j D r u s C : ℕ} {x y : ℂ} {d : Bool}

theorem still.mono (h : still P V i j) (hu : U ⊆ V) : still P U i j :=
  fun _ hx _ hy => h _ (hu hx) _ (hu hy)

def faced (P : Finset ℂ) (i j : ℕ) (d : Bool) (x y : ℂ) :=
  if d then meeting P i j x y else meeting P i j y x

theorem gain_full (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P B i (i+D*r))
    (hc : ∀ x ∈ A, ∀ y ∈ B, faced P i (i+D*r) d x y)
    (hna : 3*r ≤ A.card) (hnb : 3*r ≤ B.card)
    (hn : linearLimit 6 4 (budget D) < 6*r) (ht : factor D * u ≤ 2*r) :
    ∃ X, Full P X ∧ (A ∩ X).Nonempty ∧ u ≤ (B ∩ X).card := by
  obtain ⟨A',ha',he⟩ := exists_subset_card_eq hna
  obtain ⟨B',hb',hg⟩ := exists_subset_card_eq hnb
  have hh : ∃ X ⊆ A' ∪ B', OnConic X ∧ 6*r ≤ factor D * X.card ∧
      (A' ∩ X).Nonempty ∧ 2*r ≤ factor D * (B' ∩ X).card := by
    cases d
    · exact Reverse.rectangular_gain hp (ha'.trans ha) (hb'.trans hb) (hs.mono hb') he hg
        (fun _ hx _ hy => hc _ (ha' hx) _ (hb' hy)) hn
    exact rectangular_gain hp (ha'.trans ha) (hb'.trans hb) (hs.mono hb') he hg
      (fun _ hx _ hy => hc _ (ha' hx) _ (hb' hy)) hn
  obtain ⟨Y,hY,hQ,_,⟨x,hx⟩,hsize⟩ := hh
  obtain ⟨X,hX,hy⟩ :=
    Observers.extend (hY.trans (union_subset (ha'.trans ha) (hb'.trans hb))) hQ
  have hpos : 0 < factor D := by
    by_contra! h
    rw [show factor D = 0 by omega,zero_mul] at hsize
    omega
  refine ⟨X,hX,⟨x,inter_subset_inter ha' hy hx⟩,?_⟩
  exact (Nat.le_of_mul_le_mul_left (ht.trans hsize) hpos).trans
    (card_le_card (inter_subset_inter hb' hy))

structure Enough (D r : ℕ) : Prop where
  obs : linearLimit 6 4 (budget D) < 6*r
  five : factor D * 5 ≤ 2*r

theorem missing (hp : Regular P) (hf : Full P X) (ha : A ⊆ P) (hb : B ⊆ P)
    (hs : still P B i (i+D*r))
    (hc : ∀ x ∈ A, ∀ y ∈ B, faced P i (i+D*r) d x y)
    (hnb : 3*r ≤ (B ∩ X).card) (hn : Enough D r) : (A \ X).card < 3*r := by
  by_contra! hh
  obtain ⟨Y,hy,⟨x,hx⟩,he⟩ :=
    gain_full hp (sdiff_subset.trans ha) (inter_subset_left.trans hb) (hs.mono inter_subset_left)
      (d:=d) (fun _ hx _ hy => hc _ (mem_sdiff.mp hx).1 _ (mem_inter.mp hy).1) hh hnb hn.obs hn.five
  have he' : X = Y := hf.same hp.gen hy
    (he.trans (card_le_card (inter_subset_inter inter_subset_right (Subset.refl _))))
  rw [←he'] at hx
  exact (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hx).2

def ahead (P B : Finset ℂ) (i j : ℕ) :=
  P.filter fun x => ∀ y ∈ B, meeting P i j x y

def behind (P A : Finset ℂ) (i j : ℕ) :=
  P.filter fun y => ∀ x ∈ A, meeting P i j x y

def hull (P A B : Finset ℂ) (i j : ℕ) := ahead P B i j ∪ behind P A i j

theorem ordered_cap (hp : Regular P) (ha : A ⊆ P) (hx : x ∈ P)
    (hm : ∀ y ∈ A, i ≤ tick P x y ∧ tick P x y < j)
    (hn : ∀ y ∈ A, x ≠ y) : A.card ≤ j-i := by
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn (tick P x)
  · intro y hy
    exact mem_Ico.mpr (hm _ hy)
  intro y hy z hz he
  exact hp.unique (show Edge P (tick P x z) x y from ⟨hx,ha hy,hn _ hy,he⟩)
    ⟨hx,ha hz,hn _ hz,rfl⟩

theorem hull_size (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (hn : A.Nonempty) (hm : B.Nonempty) (i j : ℕ) :
    (hull P A B i j).card ≤ 2*(j-i) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hm
  rw [two_mul]
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply ordered_cap hp (filter_subset ..) (hb hy)
    · intro z hz
      rw [tick_symm]
      exact ((mem_filter.mp hz).2 y hy).2
    exact fun z hz => ne_of_apply_ne _ ((mem_filter.mp hz).2 y hy).1.ne'
  exact ordered_cap hp (filter_subset ..) (ha hx)
    (fun z hz => ((mem_filter.mp hz).2 x hx).2)
    (fun z hz => ne_of_apply_ne _ ((mem_filter.mp hz).2 x hx).1.ne)

structure Widths (D r C s : ℕ) : Prop where
  first : linearLimit 6 4 (budget D) < 6*r
  second : Enough C s
  shrink : D*r=C*s
  ratio : factor D * (3*s) ≤ 2*r
  room : 2*s ≤ r

theorem whole_rectangle (hp : Regular P) (ha : A ⊆ P) (hb : B ⊆ P)
    (sa : still P A i (i+D*r)) (sb : still P B i (i+D*r))
    (hc : ∀ x ∈ A, ∀ y ∈ B, meeting P i (i+D*r) x y)
    (hna : 3*r ≤ A.card) (hnb : 3*r ≤ B.card)
    (hn : Widths D r C s) :
    ∃ X, Full P X ∧ (hull P A B i (i+D*r) \ X).card ≤ 6*s := by
  obtain ⟨X,hX,_,hsize⟩ :=
    gain_full hp ha hb sb (d:=true) hc hna hnb hn.first hn.ratio
  have h₀ := hn.shrink
  rw [h₀] at sa sb hc ⊢
  let U := ahead P B i (i+C*s)
  let V := behind P A i (i+C*s)
  have hU : A ⊆ U := fun _ hx => mem_filter.mpr ⟨ha hx,hc _ hx⟩
  have hup : U ⊆ P := filter_subset ..
  have hvp : V ⊆ P := filter_subset ..
  have h₁ : (U \ X).card < 3*s := missing hp hX hup hb sb
    (d:=true) (fun _ hx _ hy => (mem_filter.mp hx).2 _ hy) hsize hn.second
  have hA : 3*s ≤ (A ∩ X).card := by
    have he : (A \ X).card ≤ (U \ X).card :=
      card_le_card (sdiff_subset_sdiff hU (Subset.refl _))
    have := card_sdiff_add_card_inter A X
    have := hn.room
    omega
  have h₂ : (V \ X).card < 3*s := missing hp hX hvp ha sa
    (d:=false) (fun _ hx _ hy => (mem_filter.mp hx).2 _ hy) hA hn.second
  refine ⟨X,hX,?_⟩
  have he : hull P A B i (i+C*s) \ X = U \ X ∪ V \ X := by
    change (U ∪ V) \ X = _
    ext
    simp
    tauto
  rw [he]
  exact (card_union_le ..).trans (by omega)
end Directions.Wiring.Sectors
