module

public import Lift30.Background.Orders.Corona28Charts
public import Directions.Conic.PetalDensity

/-!
# Inversion of an arbitrary fixed periodic direction set

Write D for the code support and h for its full rotational order.
The inverse problem on the unit circle reduces to finding the possible
product roots B of the quotient, a problem on at most 2|D|/h possible
phases. Every admissible deletion of the lifted rim works.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q R S T B D E : Finset ℂ} {q r h k n m N : ℕ} {a b c p z : ℂ} {F G : PlaneMap}

/-- The quotient of the negative direction codes. -/
def labels (D : Finset ℂ) (h : ℕ) := (D.image (-·)).image (·^h)

/-- A possible quotient of the rim. -/
structure Seed (D : Finset ℂ) (h : ℕ) (B : Finset ℂ) : Prop where
  unit : UnitSet B
  prod : B*B = labels D h
  size : 2*(B.card*h) = D.card+h

theorem Periodic.neg (hp : Periodic D h) : Periodic (D.image (-·)) h := by
  intro x hx z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,hp x hx w hw,(mul_neg ..).symm⟩

theorem labels_unit (hu : UnitSet D) (h : ℕ) : UnitSet (labels D h) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [norm_pow,norm_neg,hu _ hy,one_pow]

theorem labels_count (hu : UnitSet D) (hp : Periodic D h) (hh : 0<h) :
    (labels D h).card*h = D.card := by
  have hn : UnitSet (D.image (-·)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [norm_neg,hu _ hx]
  exact (hp.neg.count hh hn).symm.trans (card_image_of_injective _ neg_injective)

theorem labels_inverse (hu : UnitSet D) (hp : Periodic D h) (hh : 0<h) :
    (lift h (labels D h)).image (-·) = D := by
  have hn : UnitSet (D.image (-·)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [norm_neg,hu _ hx]
  rw [labels,hp.neg.fill hh hn,image_image]
  simp

theorem Seed.candidates (hs : Seed D h B) :
    B ⊆ lift 2 (labels D h) := by
  intro x hx
  rw [mem_lift (by decide : 0<2),←hs.prod,pow_two]
  exact mul_mem_mul hx hx

theorem Seed.card (hs : Seed D h B) (hu : UnitSet D) (hp : Periodic D h) (hh : 0<h) :
    2*B.card = (labels D h).card + 1 := by
  apply Nat.eq_of_mul_eq_mul_right hh
  rw [mul_assoc,hs.size,Nat.succ_mul,labels_count hu hp hh]

theorem unit_seed (hu : UnitSet P) (hm : (codes P).card+5≤2*P.card)
    (hh : 0<h) (hp : Exact (codes P) h) :
    Seed (codes P) h (P.image (·^h)) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [norm_pow,hu _ hx,one_pow]
  · have hd := (unit_frame hu (by rwa [card_lines])).1
    have hi : (codes P).image (-·) = P*P := by rw [hd,image_image];simp
    rw [labels,hi]
    exact (image_mul (powMonoidHom h) (s:=P) (t:=P)).symm
  obtain ⟨A,rfl⟩ := exists_lift hu
  rw [card_codes_units hu,card_coords] at hm
  have hall := Turn.has_all hu hm
  have hA : A.Nonempty := card_pos.mp (by omega)
  let H := (A*A).mulStabilizer
  have hx : Completion A H (A*H) := ⟨hA,rfl,rfl,by rw [hall];omega⟩
  have he : Exact (codes (coords A)) H.card := by
    rw [codes_units hu,←hall]
    exact exact_neg (full_order (hA.mul hA))
  have hc : Congruent (codes (coords A)) (codes (coords A)) := ⟨1,norm_one,.inl (by simp)⟩
  have hq := hc.order hh hx.positive hp he
  rw [hq,card_codes_units hu,←hall,coords,image_image]
  exact (congrArg (2*·) hx.size).symm.trans hx.balance.symm

theorem Seed.codes_lift (hs : Seed D h B) (hu : UnitSet D) (hp : Periodic D h) (hh : 3≤h) :
    codes (lift h B) = D := by
  rw [chords_lift hh hs.unit,hs.prod,labels_inverse hu hp (by omega)]

theorem Seed.population (hs : Seed D h B) (hh : 0<h) :
    2*(lift h B).card = D.card+h := by
  rw [card_lift hh hs.unit,hs.size]

/-- All deletions up to the specified threshold preserve the directions.
The stronger margin 3 here is intentional. The inverse theorem uses 5. -/
theorem Seed.delete (hs : Seed D h B) (hu : UnitSet D) (hp : Periodic D h)
    (hh : 0<h) (hP : P⊆lift h B) (hm : D.card+3 ≤ 2*P.card) : codes P = D := by
  have hc := hs.population hh
  have hl := card_le_card hP
  have h3 : 3≤h := by omega
  have he := hs.codes_lift hu hp h3
  have hi := hs.unit.lifted hh
  have hpu : UnitSet P := fun x hx => hi _ (hP hx)
  refine Subset.antisymm ((codes_mono hP).trans he.subset) ?_
  intro d hd
  have hdd : -d∈products (lift h B) := by
    rw [products,he]
    exact mem_image_of_mem _ hd
  obtain ⟨x,hx,y,hy,_,hxy⟩ := (mem_products hi).mp hdd
  have hx' := unit_ne (hi _ hx)
  have hy' := unit_ne (hi _ hy)
  let Z := fun u : ℂ => x*u
  let W := fun u : ℂ => y/u
  have ha : -d ∈ products P := by
    refine find_pair (h:=h) (Z:=Z) (W:=W) (r:=(lift h B).card-P.card)
      (mul_right_injective₀ hx').injOn ?_ ?_ ?_ ?_ hP (by omega) (by omega) hpu
    · intro u _ v _ heq
      apply inv_injective
      apply mul_left_cancel₀ hy'
      exact heq
    · intro u hu'
      rw [show Z u = x*u from rfl,mem_lift hh,mul_pow,(mem_roots hh).mp hu',mul_one]
      exact (mem_lift hh).mp hx
    · intro u hu'
      rw [show W u = y/u from rfl,mem_lift hh,div_pow,(mem_roots hh).mp hu',div_one]
      exact (mem_lift hh).mp hy
    intro u hu'
    unfold Z W
    rw [mul_assoc,mul_div_cancel₀ _ (unit_ne (roots_unit hh hu')),hxy]
  obtain ⟨t,ht,ht'⟩ := mem_image.mp ha
  rw [neg_inj] at ht'
  exact ht' ▸ ht

theorem unit_iff (hu : UnitSet D) (hp : Exact D h) (hh : 0<h) (hm : D.card+5≤2*P.card) :
    (UnitSet P ∧ codes P=D) ↔ ∃ B, Seed D h B ∧ P⊆lift h B := by
  constructor
  · rintro ⟨hP,rfl⟩
    refine ⟨_,unit_seed hP hm hh hp,fun x hx => (mem_lift hh).mpr (mem_image_of_mem _ hx)⟩
  rintro ⟨B,hb,hP⟩
  exact ⟨fun _ hx => hb.unit.lifted hh _ (hP hx),hb.delete hu hp.periodic hh hP (by omega)⟩

theorem unit_exists_iff (hu : UnitSet D) (hp : Exact D h) (hh : 0<h) (hm : D.card+5≤2*n) :
    (∃ P : Finset ℂ, P.card=n ∧ UnitSet P ∧ codes P=D) ↔
      2*n ≤ D.card+h ∧ ∃ B, Seed D h B := by
  constructor
  · rintro ⟨P,rfl,hP,rfl⟩
    have hs := unit_seed hP hm hh hp
    have ht : P ⊆ lift h (P.image (·^h)) := fun _ hx =>
      (mem_lift hh).mpr (mem_image_of_mem _ hx)
    have := card_le_card ht
    have := hs.population hh
    exact ⟨by omega,_,hs⟩
  rintro ⟨hn,B,hb⟩
  have := hb.population hh
  obtain ⟨P,_,hP,hc⟩ := exists_subsuperset_card_eq (empty_subset (lift h B))
    (show (∅ : Finset ℂ).card ≤ n by simp) (by omega : n≤(lift h B).card)
  exact ⟨P,hc,(unit_iff hu hp hh (by omega)).mpr ⟨B,hb,hP⟩⟩

end Directions.Corona

