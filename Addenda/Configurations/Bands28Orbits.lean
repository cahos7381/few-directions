module

public import Addenda.Configurations.Bands28Klein

/-!
# Class count and the correction for antipode-free selections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}

def act (d : ℂ) (i : Bool × Bool) (X : Finset ℂ) :=
  let W := if i.2 then flip d X else X
  if i.1 then -W else W

theorem act_comp (hd : d≠0) (i j X) :
    act d i (act d j X)=act d (Turn.Neck.plus i j) X := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [Turn.Neck.plus,act,flip_sign hd,flip_flip hd]

theorem transport (hd : d≠0) (i X) :
    (univ.filter (fun j => act d j (act d i X)=act d i X)).card=
    (univ.filter (fun j => act d j X=act d i X)).card := by
  let f := fun j => Turn.Neck.plus j i
  refine card_bij' (fun j _ => f j) (fun j _ => f j) ?_ ?_
    (fun j _ => Turn.Neck.plus_twice ..) (fun j _ => Turn.Neck.plus_twice ..)
  · exact fun j hj => mem_filter.mpr ⟨mem_univ _,by
      unfold f;rw [←act_comp hd];exact (mem_filter.mp hj).2⟩
  exact fun j hj => mem_filter.mpr ⟨mem_univ _,by
    unfold f;rw [act_comp hd,Turn.Neck.plus_twice];exact (mem_filter.mp hj).2⟩

theorem act_iff :
    (X=Y ∨ -X=Y ∨ flip d X=Y ∨ -flip d X=Y) ↔
      ∃ i∈(univ : Finset (Bool × Bool)), act d i X=Y := by
  constructor
  · rintro (h|h|h|h)
    · exact ⟨(false,false),mem_univ _,h⟩
    · exact ⟨(true,false),mem_univ _,h⟩
    · exact ⟨(false,true),mem_univ _,h⟩
    exact ⟨(true,true),mem_univ _,h⟩
  rintro ⟨⟨a,b⟩,-,rfl⟩
  cases a <;> cases b <;> simp [act]

theorem mem_one_hole (hk : 0<k) (hd : d^k=-1) :
    X∈catalogue (hole k d) ↔ Choice X k d ∧ RigidChoice X :=
  (in_catalogue (hole_unit hk d) (hole_odd hk (double_root hk hd))).trans
    (solution_hole hk hd)

theorem Choice.fixed (s : Choice X k d) : -flip d X=X ↔ AntipodeFree X := by
  have he : flip d X=roots (2*k) \ X := s.mirror_image
  rw [he,neg_eq_iff_eq_neg]
  constructor
  · intro h x hx hn
    have hh : -x∈roots (2*k) \ X := by rw [h];exact neg_mem_neg hx
    exact (mem_sdiff.mp hh).2 hn
  intro hf
  symm
  refine eq_of_subset_of_card_le ?_ (by
    rw [card_sdiff_of_subset s.sub,card_roots s.pos,card_neg,s.size];omega)
  intro z hz
  have hx := mem_neg'.mp hz
  have hm := (mem_roots s.pos).mp (s.sub hx)
  rw [(even_two_mul _).neg_pow] at hm
  exact mem_sdiff.mpr ⟨(mem_roots s.pos).mpr hm,fun h => hf z h hx⟩

theorem Choice.not_fixed (s : Choice X k d) : flip d X≠X := by
  intro he
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<X.card by rw [s.size];exact s.positive)
  have hv : z∈flip d X := he.symm.subset hz
  exact (mem_sdiff.mp (s.mirror_image.subset hv)).2 hz

theorem RigidChoice.not_neg (s : RigidChoice X) : -X≠X := by
  intro he
  have h := s (-1) (fun z hz => by
    rw [neg_one_mul];exact he.subset (neg_mem_neg hz))
  norm_num at h

def oppositeFree (k : ℕ) (d : ℂ) := (catalogue (hole k d)).filter AntipodeFree

theorem four (hh : 0<h) (hk : 0<k) (hd : d^k=-1) (hn : 5≤k*h) :
    (models (hole k d) h).card*4 =
    (catalogue (hole k d)).card+(oppositeFree k d).card := by
  let C := catalogue (hole k d)
  have he := double_root hk hd
  have hv := unit_ne (roots_unit (by omega : 0<2*k) he)
  have ht {X : Finset ℂ} : X∈C ↔ Solution X (hole k d) := in_catalogue (hole_unit hk d) (hole_odd hk he)
  have hact : ∀ i∈(univ : Finset (Bool × Bool)), ∀ X∈C, act d i X∈C := by
    rintro ⟨a,b⟩ - X hx
    have s := ht.mp hx
    apply ht.mpr
    cases a <;> cases b
    · exact s
    · exact s.flip hk he
    · exact s.neg
    exact (s.flip hk he).neg
  have hp := Turn.Neck.orbits C univ (act d) (label h) hact
    (fun _ hx _ hy => (same_label hh hk he (ht.mp hx) (ht.mp hy) hn).trans act_iff)
    (fun _ _ i _ => transport hv i _)
  have he₁ : (C.filter fun X => -X=X)=∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
    ((mem_one_hole hk hd).mp (mem_filter.mp hx).1).2.not_neg (mem_filter.mp hx).2
  have he₂ : (C.filter fun X => flip d X=X)=∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
    ((mem_one_hole hk hd).mp (mem_filter.mp hx).1).1.not_fixed (mem_filter.mp hx).2
  have he₃ : (C.filter fun X => -flip d X=X)=oppositeFree k d := by
    ext X
    rw [oppositeFree,mem_filter,mem_filter]
    exact and_congr_right fun hx => ((mem_one_hole hk hd).mp hx).1.fixed
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool] at hp
  simp only [act,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,ite_true,
    Bool.false_eq_true,ite_false,filter_true,he₁,he₂,he₃,card_empty] at hp
  unfold models
  change (C.image (label h)).card*4=C.card+_
  omega

end Bands
end Directions
