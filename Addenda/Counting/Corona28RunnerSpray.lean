module

public import Addenda.Counting.Corona28RunnerInverse

/-!
# Whole inverse fibres and one isolated point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b z x y : ℂ}

/-- A normalized root with one singleton fibre and r complete h-fibres. -/
def spray (h : ℕ) (C : Finset ℂ) := insert 1 (Phase.lift h C)

/-- All h(2r+1)-st roots except the nonidentity h-th roots. -/
def fringe (h r : ℕ) := spray h (pairs r)

theorem mem_spray (hh : 0<h) : x∈spray h C ↔ x=1 ∨ x^h∈C := by
  rw [spray,mem_insert,mem_lift hh]

theorem pairs_unit (r : ℕ) : UnitSet (pairs r) := fun _ hx =>
  roots_unit (by omega) (mem_erase.mp hx).2

theorem spray_unit (hh : 0<h) (hu : UnitSet C) : UnitSet (spray h C) := by
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact norm_one
  exact hu.lifted hh _ hx

theorem spray_size (hh : 0<h) (hs : C⊆pairs r) :
    (spray h C).card=C.card*h+1 := by
  have hn : 1∉Phase.lift h C := by
    rw [mem_lift hh,one_pow]
    exact fun ho => (mem_erase.mp (hs ho)).1 rfl
  rw [spray,card_insert_of_notMem hn,card_lift hh (fun _ hx => pairs_unit r _ (hs hx))]

theorem fringe_size (hh : 0<h) (r : ℕ) : (fringe h r).card=2*(r*h)+1 := by
  rw [fringe,spray_size hh (Subset.refl _),pairs_card,mul_assoc]

theorem fringe_unit (hh : 0<h) (r : ℕ) : UnitSet (fringe h r) := spray_unit hh (pairs_unit _)

theorem fringe_odd (hh : 0<h) (r : ℕ) : Odd (fringe h r).card :=
  ⟨r*h,by rw [fringe_size hh,two_mul]⟩

theorem fringe_one (h r : ℕ) : 1∈fringe h r := mem_insert_self ..

theorem fringe_eq (hh : 0<h) (r : ℕ) :
    fringe h r=roots (h*(2*r+1)) \ (roots h).erase 1 := by
  ext x
  rw [fringe,mem_spray hh,pairs,mem_erase,mem_roots (by omega),mem_sdiff,
    mem_roots (by positivity),pow_mul,mem_erase,mem_roots hh]
  by_cases hx : x=1
  · simp [hx]
  simp [hx,and_comm]

theorem fringe_sub (hh : 0<h) : fringe h r⊆roots (h*(2*r+1)) := by
  rw [fringe_eq hh];exact sdiff_subset

theorem fringe_isolated (hh : 0<h) (hx : x∈fringe h r) (hp : x^h=1) : x=1 :=
  ((mem_spray hh).mp hx).resolve_right (fun ho => (mem_erase.mp ho).1 hp)

theorem extra_root (hh : 3≤h) : ∃ z∈roots h, z^2≠1 := by
  by_contra! hn
  have hs : roots h⊆roots 2 := fun _ hx => (mem_roots (by decide)).mpr (hn _ hx)
  have hc := card_le_card hs
  rw [card_roots (by omega),card_roots (by decide)] at hc
  omega

theorem fringe_rigid (hh : 3≤h) (r : ℕ) : RigidChoice (fringe h r) := by
  have hp : 0<h := by omega
  obtain ⟨z,hz,hn⟩ := extra_root hh
  intro a ha
  have hm : a∈fringe h r := by simpa using ha _ (fringe_one h r)
  have hv := unit_ne (fringe_unit hp r _ hm)
  rcases (mem_spray hp).mp hm with he|he
  · exact he
  have hx : a⁻¹*z∈fringe h r := by
    apply (mem_spray hp).mpr
    right
    rw [mul_pow,(mem_roots hp).mp hz,mul_one,inv_pow]
    exact pairs_inv he
  have hy := ha _ hx
  rw [mul_inv_cancel_left₀ hv] at hy
  have he := fringe_isolated hp hy ((mem_roots hp).mp hz)
  exact (hn (by rw [he,one_pow])).elim

theorem fringe_not_punctured (hh : 3≤h) (hr : 0<r) :
    ¬Punctured (fringe h r) (r*h+1) := by
  have hp : 0<h := by omega
  obtain ⟨z,hz,hn⟩ := extra_root hh
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(pairs r).card by rw [pairs_card];omega)
  obtain ⟨x,hx⟩ := root_exists hp (unit_ne (pairs_unit r _ hy))
  have hx' : x∈fringe h r := (mem_spray hp).mpr (.inr (by rwa [hx]))
  have hx'' : z*x∈fringe h r := (mem_spray hp).mpr (.inr (by
    rw [mul_pow,(mem_roots hp).mp hz,one_mul,hx];exact hy))
  rintro ⟨a,ha,he⟩
  have hs : ∀ u∈fringe h r, u^(2*(r*h+1))=a^(2*(r*h+1)) := by
    intro u hu
    rw [he] at hu
    obtain ⟨v,hv,rfl⟩ := mem_shift.mp hu
    rw [mul_pow,(mem_roots (by omega)).mp (mem_erase.mp hv).2,mul_one]
  have he' := hs _ hx''
  rw [mul_pow,hs _ hx'] at he'
  have hf := mul_right_cancel₀ (pow_ne_zero _ (unit_ne ha)) (he'.trans (one_mul _).symm)
  apply hn
  rwa [show 2*(r*h+1)=h*(2*r)+2 by ring,pow_add,pow_mul,(mem_roots hp).mp hz,
    one_pow,one_mul] at hf

theorem Orientation.unit (s : Orientation (pairs r) C) : UnitSet C :=
  fun _ hx => pairs_unit _ _ (s.sub hx)

theorem Orientation.cover (s : Orientation (pairs r) C) : C∪C*C=pairs r := by
  have hu : C⊆roots (2*r+1) := s.sub.trans (erase_subset ..)
  have hx : insert 1 C⊆roots (2*r+1) := insert_subset (one_mem_roots (by omega)) hu
  have hn : 1∉C := fun h => (mem_erase.mp (s.sub h)).1 rfl
  have hh : insert 1 C⊆layer (2*r+1) ((1:ℂ)*1^0) := by simpa [root_layer_one]
  have hm := layer_full (by omega : 0<2*r+1) norm_one norm_one hh hh (by
    rw [card_insert_of_notMem hn,s.pairs_size];omega)
  simp only [one_pow,mul_one,root_layer_one] at hm
  ext x
  rw [mem_union]
  constructor
  · rintro (hx|hx)
    · exact s.sub hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
    exact mem_erase.mpr ⟨fun he => (s.toggle y (s.sub hy)).mp
      ((eq_inv_of_mul_eq_one_right he) ▸ hz) hy,mul_mem_roots (by omega) (hu hy) (hu hz)⟩
  intro hx
  have hp := (mem_erase.mp hx).2
  rw [←hm] at hp
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hp
  rcases mem_insert.mp hy with rfl|hy <;> rcases mem_insert.mp hz with rfl|hz
  · exact ((mem_erase.mp hx).1 (one_mul _)).elim
  · exact .inl (by simpa)
  · exact .inl (by simpa)
  exact .inr (mul_mem_mul hy hz)

theorem spray_product (hh : 0<h) (hu : UnitSet C) :
    spray h C*spray h C=spray h (C∪C*C) := by
  have he : Phase.lift h (C∪C*C)=Phase.lift h C∪Phase.lift h (C*C) := by
    ext x;rw [mem_lift hh,mem_union,mem_union,mem_lift hh,mem_lift hh]
  rw [spray,spray,he,lift_product hh hu]
  ext x
  rw [mem_insert,mem_union]
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · exact .inl (one_mul _)
    · exact .inr (.inl (by simpa))
    · exact .inr (.inl (by simpa))
    exact .inr (.inr (mul_mem_mul ha hb))
  rintro (rfl|hx|hx)
  · exact mem_mul.mpr ⟨1,mem_insert_self ..,1,mem_insert_self ..,one_mul _⟩
  · exact mem_mul.mpr ⟨1,mem_insert_self ..,x,mem_insert_of_mem hx,one_mul _⟩
  exact mul_subset_mul (subset_insert ..) (subset_insert ..) hx

theorem Orientation.solution (s : Orientation (pairs r) C) (hh : 0<h) :
    Solution (spray h C) (fringe h r) := by
  refine ⟨spray_unit hh s.unit,by rw [spray_product hh s.unit,s.cover];rfl,?_⟩
  rw [spray_size hh s.sub,s.pairs_size,fringe_size hh];omega

end Directions.Corona
