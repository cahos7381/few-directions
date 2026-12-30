module

public import Addenda.Counting.Corona28RunnerOverlap

/-!
# An exact second family for every h at least three
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b z x y : ℂ}

theorem spray_inj (hh : 0<h) (s : Orientation (pairs r) C) (t : Orientation (pairs r) D)
    (he : spray h C=spray h D) : C=D := by
  have hn {E : Finset ℂ} (u : Orientation (pairs r) E) : 1∉Phase.lift h E := by
    rw [mem_lift hh,one_pow]
    exact fun h => (mem_erase.mp (u.sub h)).1 rfl
  apply lift_injective hh s.unit t.unit
  have hx := congrArg (fun X : Finset ℂ => X.erase 1) he
  rwa [spray,spray,erase_insert (hn s),erase_insert (hn t)] at hx

theorem spray_not_neg (hh : 0<h) (s : Orientation (pairs r) C) : -1∉spray h C := by
  intro hx
  have he : ((-1:ℂ)^h)⁻¹=(-1:ℂ)^h := by rw [←inv_pow,inv_neg,inv_one]
  exact pairs_free (s.sub (((mem_spray hh).mp hx).resolve_left (by norm_num))) he

def sprays (h r : ℕ) := (orientations (pairs r)).image (spray h)

theorem spray_count (hh : 0<h) (r : ℕ) : (sprays h r).card=2^r := by
  rw [sprays,←pairs_count]
  apply card_image_of_injOn
  exact fun _ hs _ ht he => spray_inj hh (mem_orientations.mp hs) (mem_orientations.mp ht) he

theorem in_sprays (hh : 0<h) (hx : X∈sprays h r) :
    Solution X (fringe h r) ∧ 1∈X ∧ -1∉X := by
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hx
  have s := mem_orientations.mp hC
  exact ⟨s.solution hh,mem_insert_self ..,spray_not_neg hh s⟩

theorem fringe_catalogue (hh : 3≤h) (r : ℕ) :
    catalogue (fringe h r)=sprays h r ∪ (sprays h r).image (-·) := by
  have hp : 0<h := by omega
  ext X
  rw [in_catalogue (fringe_unit hp _) (fringe_odd hp _),mem_union]
  constructor
  · intro s
    rcases Rosette.anchor s hh with hx|hx
    · exact .inl (mem_image.mpr (Rosette.paint s hh hx))
    exact .inr (mem_image.mpr ⟨-X,mem_image.mpr (Rosette.paint s.neg hh hx),neg_neg _⟩)
  rintro (hx|hx)
  · exact (in_sprays hp hx).1
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hx
  exact (in_sprays hp hY).1.neg

theorem fringe_count (hh : 3≤h) (r : ℕ) :
    (catalogue (fringe h r)).card=2^(r+1) := by
  have hp : 0<h := by omega
  have hd : Disjoint (sprays h r) ((sprays h r).image (-·)) := by
    rw [disjoint_left]
    intro X hx hx'
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx'
    exact (in_sprays hp hx).2.2 (mem_neg.mpr ⟨_,(in_sprays hp hy).2.1,rfl⟩)
  rw [fringe_catalogue hh,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,
    spray_count hp,←mul_two,pow_succ]

theorem fringe_exact (hh : 3≤h) (hr : 0<r) :
    UnitSet (fringe h r) ∧ RigidChoice (fringe h r) ∧ ¬Punctured (fringe h r) (r*h+1) ∧
    (fringe h r).card+1=2*(r*h+1) ∧ (catalogue (fringe h r)).card=2^(r+1) := by
  have hp : 0<h := by omega
  exact ⟨fringe_unit hp _,fringe_rigid hh _,fringe_not_punctured hh hr,
    by rw [fringe_size hp];omega,fringe_count hh _⟩

theorem fringe_cubic (hr : 0<r) :
    ∃ T:Finset ℂ, UnitSet T ∧ RigidChoice T ∧ ¬Punctured T (3*r+1) ∧
      T.card+1=2*(3*r+1) ∧ (catalogue T).card=2^(r+1) := by
  rw [mul_comm 3 r]
  exact ⟨_,fringe_exact (by decide : 3≤3) hr⟩

end Directions.Corona
