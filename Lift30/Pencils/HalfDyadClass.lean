/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadLevel

/-!
# Every four-point strict expansion in residue characteristic two
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {h : ℕ} {F : Form} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

theorem classify (hv : v 2<1) (hh : 0<h) (g : Sample T X Y h F)
    (e : Expands v T X Y) (ht : T.card=4) :
    ∃ a∈T, Pattern (T.image fun j => (X j/X a,Y j/Y a)) := by
  obtain ⟨a,b,c,d,hs,hab,hcd,h₁,h₂,h₃⟩ := two_pairs hv hh g e ht
  have ha : a∈T := by rw [hs];simp
  have hb : b∈T := by rw [hs];simp
  have hc : c∈T := by rw [hs];simp
  have hd : d∈T := by rw [hs];simp
  have nx : X a≠0 := unit_ne (roots_unit hh (g.hx a ha))
  have ny : Y a≠0 := unit_ne (roots_unit hh (g.hy a ha))
  obtain ⟨q,hq,hq',he⟩ := common e g.hj ha
  have hl : v (X a-X c)=q := by rw [he a ha c hc,h₃,mul_one]
  have hp {i j} (hi : i∈T) (hj : j∈T) (hn : i≠j) (hh' : v (Y i-Y j)<1) :=
    close_level hv hh (g.hx i hi) (g.hx j hj) (g.hx a ha) (g.hx c hc)
      (g.hy i hi) (g.hy j hj) (fun h => hn (g.hi hi hj h)) hq hq' hh' hl (he i hi j hj)
  obtain ⟨hy₁,hx₁⟩ := hp ha hb hab h₁
  obtain ⟨hy₂,hx₂⟩ := hp hc hd hcd h₂
  obtain ⟨k,hk,_⟩ := spectrum hv hh (g.hx a ha) (g.hx b hb)
    (e.close (fun _ hj => valroot v hh (g.hy _ hj)) ha hb) (fun h => hab (g.hi ha hb h))
  rw [hx₁] at hk
  have hqk : q^(2^(k+1))=v 2 := by rw [pow_succ',pow_mul,hk]
  have short {x y : ℂ} (hx : x∈roots h) (hy : y∈roots h)
      (h : v (x-y)=q^2) : (y/x)^(2^k)= -1 := by
    apply opposite hv hh hy hx
    · rw [v.map_sub_swap,h]
      exact lt_of_le_of_lt (pow_le_of_le_one zero_le hq'.le (by decide : (2:ℕ)≠0)) hq'
    rw [v.map_sub_swap,h,hk]
  have long {x y : ℂ} (hx : x∈roots h) (hy : y∈roots h) (h : v (x-y)=q) :
      (y/x)^(2*2^k)= -1 := by
    rw [←pow_succ']
    exact opposite hv hh hy hx (by rw [v.map_sub_swap,h];exact hq') (by rw [v.map_sub_swap,h,hqk])
  have hF (i) (hi : i∈T) : (F.scale (X a) (Y a)).Holds (X i/X a) (Y i/Y a) := by
    rw [Form.scale_iff,mul_div_cancel₀ _ nx,mul_div_cancel₀ _ ny]
    exact g.holds i hi
  have ho := hF a ha
  rw [div_self nx,div_self ny] at ho
  have hf := quad_of_holds (scale_proper g.proper nx ny) ho (hF b hb) (hF c hc) (hF d hd)
  refine ⟨a,ha,?_⟩
  rw [hs,image_insert,image_insert,image_insert,image_singleton,div_self nx,div_self ny]
  apply raw (k:=k) hv hh _ _ (short (g.hx _ ha) (g.hx _ hb) hx₁)
    (long (g.hx _ ha) (g.hx _ hc) hl) _ (long (g.hy _ ha) (g.hy _ hb) hy₁) _ hf
  · rw [div_pow,(mem_roots hh).mp (g.hy _ ha),(mem_roots hh).mp (g.hy _ hc),div_one]
  · rw [ratio_level (valroot v hh (g.hy _ ha)),v.map_sub_swap,h₃]
  · rw [div_div_div_cancel_right₀ nx]
    exact short (g.hx _ hc) (g.hx _ hd) hx₂
  rw [div_div_div_cancel_right₀ ny]
  exact long (g.hy _ hc) (g.hy _ hd) hy₂


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
