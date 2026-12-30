module

public import Lift30.Background.Groups.BoundedCoverPeriod

/-!
# Translate the unique axis to inversion
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
structure Centered (A : Finset G) (k : ℕ) : Prop extends Critical A k where
  depth : 3≤lost A
  one : 1∈A
  inv : ∀ {x}, x∈A → x⁻¹∈A

theorem move_labels (A : Finset G) (p : G) :
    restricted (translate p A)=translate (p*p) (restricted A) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_restricted.mp h
    obtain ⟨a,ha,rfl⟩ := mem_translate_iff.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_translate_iff.mp hy
    exact mem_translate_iff.mpr ⟨a*b,mul_mem_restricted ha hb
      (fun he => hn (by rw [he])),mul_mul_mul_comm ..⟩
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp h
  obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hx
  exact mem_restricted.mpr ⟨p*a,mem_translate ha,p*b,mem_translate hb,
    fun he => hn (mul_left_cancel he),mul_mul_mul_comm ..⟩

theorem move_quots (A : Finset G) (p : G) : translate p A/translate p A=A/A := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp h
    obtain ⟨a,ha,rfl⟩ := mem_translate_iff.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_translate_iff.mp hy
    rw [mul_div_mul_comm,div_self',one_mul];exact div_mem_div ha hb
  intro h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_div.mp h
  exact mem_div.mpr ⟨p*a,mem_translate ha,p*b,mem_translate hb,by rw [mul_div_mul_comm,div_self',one_mul]⟩

theorem Critical.normalize (bnd : Critical A k) (hd : 3≤lost A) :
    ∃ B : Finset G, Centered B k ∧ B.card=A.card ∧ restricted B=restricted A := by
  obtain ⟨c,-,hc⟩ := bnd.central hd
  have h : Axis A c := ⟨by omega,hc⟩
  obtain ⟨p,hp,he⟩ := (h.focus bnd (by omega)).fixed
  let B := translate p⁻¹ A
  have hs := bnd.group.inv_mem (bnd.sub hp)
  have hl : restricted B=restricted A := (move_labels ..).trans
    (bnd.group.translate_eq (bnd.group.mul_mem hs hs))
  have hx : B.card=A.card := card_translate ..
  have ht : lost B=lost A := by rw [lost,lost,hl,hx]
  have hh : B⊆restricted B := by
    rw [hl]
    exact image_subset_iff.mpr fun _ ha => bnd.group.mul_mem hs (bnd.sub ha)
  have hk : (torsion B).card≤k := by
    rw [torsion,show B/B=A/A from move_quots ..]
    exact bnd.quota
  have hm : Full B k := ⟨hx.symm ▸ bnd.large,hh,hl.symm ▸ bnd.group,hk,bnd.parity⟩
  refine ⟨B,⟨⟨hm,by rw [hx,ht,bnd.size]⟩,by omega,?_,?_⟩,hx,hl⟩
  · rw [show B=translate p⁻¹ A by rfl,mem_translate_inv,inv_inv,mul_one];exact hp
  intro x hv
  obtain ⟨y,hy,rfl⟩ := mem_translate_iff.mp hv
  have hh' : c/y∈A := (paired_mem.mp ((h.total bnd (by omega)).symm.subset hy)).2
  rw [←he,div_eq_mul_inv,mul_assoc] at hh'
  apply mem_translate_inv.mpr
  rwa [inv_inv,mul_inv,inv_inv]

theorem Centered.focus (bnd : Centered A k) : Focus A k 1 := by
  have hh : paired A 1=A := by
    ext x
    rw [paired_mem,one_div]
    exact and_iff_left_of_imp bnd.inv
  have h := paired_card A (1:G)
  rw [hh,bnd.size] at h
  have hd := (diag_le A 1).trans bnd.quota
  have he := excess_le A 1
  have hl := bnd.depth
  unfold excess at he
  exact ⟨bnd.quota,by omega,by unfold excess;omega,by omega⟩

end Pressure.Cover

end Directions
