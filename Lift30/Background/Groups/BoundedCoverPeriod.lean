module

public import Lift30.Background.Groups.BoundedCoverDiagonal

/-!
# A lone unpaired point creates a forbidden period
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
variable (f : Axis A c)
include f

theorem Axis.period (bnd : Full A k) (hu : single A c={p}) (hy : y∈paired A c) :
    c/(p*p)*y∈paired A c := by
  have hp : p∈single A c := by simp [hu]
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hy₁,hy₂⟩ := paired_mem.mp hy
  have hv : c/p*y∈restricted A :=
    bnd.group.mul_mem (bnd.group.div_mem f.live (bnd.sub ha)) (bnd.sub hy₁)
  have hpair (z) (hz : z∈A) (hn : z≠p) : z∈paired A c := by
    by_contra h
    have hh : z∈single A c := mem_sdiff.mpr ⟨hz,h⟩
    rw [hu,mem_singleton] at hh
    contradiction
  obtain ⟨u,h₁,v,h₂,hn,he⟩ := mem_restricted.mp hv
  have ht : c/(p*p)*y*p=c/p*y := by rw [mul_right_comm,div_mul_eq_div_div,div_mul_cancel]
  by_cases h₃ : u=p
  · subst u
    rw [mul_comm] at he
    rw [mul_right_cancel (ht.trans he.symm)]
    exact hpair _ h₂ hn.symm
  by_cases h₄ : v=p
  · subst v
    rw [mul_right_cancel (ht.trans he.symm)]
    exact hpair _ h₁ hn
  have h₅ := (paired_mem.mp (hpair _ h₁ h₃)).2
  have h₆ := (paired_mem.mp (hpair _ h₂ h₄)).2
  have hm (a) (ha : a∈A) (h : c/a∈A) : p≠c/a := by
    intro ht
    exact hb (paired_mem.mpr ⟨ht ▸ h,by rw [ht,div_div_cancel];exact ha⟩)
  have hv : c/u*(c/v)=p*(c/y) := by
    rw [div_mul_div_comm,he,div_mul_eq_div_div,div_div_eq_mul_div,mul_right_comm,
      mul_div_cancel_right,←mul_div_assoc,mul_comm c]
  have hw : c/u≠c/v := fun h => hn (div_right_inj.mp h)
  have hr := f.cross h₅ h₆ ha hy₂ hw (hm y hy₁ hy₂) (hm u h₁ h₅) (hm v h₂ h₆) hv
  have ht : p=y := mul_right_cancel ((hv.symm.trans hr).trans (mul_div_cancel y c).symm)
  exact (hb (ht.symm ▸ hy)).elim

theorem Axis.no_period (ht : p≠1) (h : ∀ y∈paired A c, p*y∈paired A c) :
    (paired A c).card≤4 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(paired A c).card)
  let T : Finset G := {x,p*x,x/p,c/(p*x)}
  have hh : T.card≤4 := by
    exact (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_insert_le ..).trans (Nat.add_le_add_right card_le_two _)) _)
  obtain ⟨y,hy,hm⟩ := exists_mem_notMem_of_card_lt_card (show T.card<(paired A c).card by omega)
  simp only [T,mem_insert,mem_singleton,not_or] at hm
  have hv := f.cross (paired_mem.mp (h x hx)).1 (paired_mem.mp hy).1
    (paired_mem.mp hx).1 (paired_mem.mp (h y hy)).1 (Ne.symm hm.2.1)
    (fun he => hm.2.2.1 (by rw [he,mul_div_cancel_left])) (by simpa using ht)
    (Ne.symm hm.1) (by rw [mul_assoc,mul_left_comm])
  exact hm.2.2.2 (div_eq_iff_eq_mul.mpr (hv.symm.trans (mul_comm ..))).symm

theorem Axis.total (bnd : Critical A k) (hd : 2≤lost A) : paired A c=A := by
  have hs := single_card A c
  have hv := f.leftover bnd hd
  have hh := bnd.large
  apply eq_of_subset_of_card_le (show paired A c⊆A from filter_subset ..)
  by_contra! hn
  obtain ⟨p,hp⟩ := card_eq_one.mp (by omega : (single A c).card=1)
  have ht : c/(p*p)≠1 := by
    intro h
    have he := div_eq_one.mp h
    have hm : p∈single A c := by simp [hp]
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hm
    exact hy (paired_mem.mpr ⟨hx,by rw [he,mul_div_cancel_right];exact hx⟩)
  have := f.no_period ht (fun _ hy => f.period bnd.toFull hp hy)
  omega

theorem Axis.focus (bnd : Critical A k) (hd : 2≤lost A) : Focus A k c := by
  have h := paired_card A c
  rw [f.total bnd hd,bnd.size,f.size] at h
  exact ⟨bnd.quota,f.loss,f.central,by omega⟩

end Pressure.Cover

end Directions
