module

public import Addenda.Counting.Critical28Cavity

/-!
# Passing from a full projected square to the intrinsic orbit of the holes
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


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

theorem Split.cavity (s : Split A T g b) (f : Solution A T) (hr : RigidChoice T)
    (hg : 2≤g) (hn : ¬Punctured T A.card)
    (he : proj g T = layer (proj g T).card (b^2)) :
    ∃ D d n h, Cavity T D d n h := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  let m := (proj g T).card
  let n := g*m
  have hv : 3≤m := by unfold m;have := s.outer.width;have := s.low.many;omega
  have hp : 0<m := by omega
  have hq : 0<n := Nat.mul_pos s.low.pos hp
  have hb := s.label f.unit
  have hb' := pow_ne_zero 2 (unit_ne hb)
  obtain ⟨d,hd,hd'⟩ := (s.sparse f hr hg).witness
  rw [f.labels] at hd'
  rw [←pow_two] at hd
  have hd₀ : ‖d‖=1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one s.low.pos.ne').mp
    (by rw [←norm_pow,hd,norm_pow,hb,one_pow,one_pow])
  have hd₁ := unit_ne hd₀
  have hw (x : ℂ) : x∈layer n d ↔ x^g∈proj g T := by
    have hl : proj g T=layer m (b^2) := he
    rw [mem_layer hq hd₁,hl,mem_layer hp hb']
    unfold n
    rw [pow_mul,pow_mul,hd]
  have hs : T⊆layer n d := fun _ hx => (hw _).mpr (in_proj.mpr ⟨_,hx,rfl⟩)
  let D := layer n d \ T
  have hD : d∈D := mem_sdiff.mpr ⟨(mem_layer hq hd₁).mpr rfl,hd'⟩
  have hsmall : D.card+T.card=n := by
    rw [show D=layer n d \ T from rfl,card_sdiff_add_card_eq_card hs,card_layer hq hd₁]
  have hm : 2≤D.card := by
    by_contra! hl
    have hc := card_pos.mpr (show D.Nonempty from ⟨d,hD⟩)
    have ht' := f.width
    have hl' : n=2*A.card := by omega
    apply hn
    apply to_hole (by omega) f.width.symm ht
    rw [←hl']
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    rw [mem_roots hq,div_pow,(mem_layer hq hd₁).mp (hs hx),
      (mem_layer hq hd₁).mp (hs hy),div_self (pow_ne_zero _ hd₁)]
  have hi (x : ℂ) (hx : x∈D) : x^g=b*b := by
    by_contra h
    have hu := (hw x).mp (mem_sdiff.mp hx).1
    rw [←f.labels] at hu
    exact (mem_sdiff.mp hx).2 (f.labels.subset ((s.sparse f hr hg).outer f.unit hu h))
  have hdo : InOrbit D g := fun x hx y hy => (hi x hx).trans (hi y hy).symm
  obtain ⟨j,hj⟩ := common_span hdo s.low.pos
  have hdj := hj.divides (fun _ hx => layer_unit hq hd₀ (mem_sdiff.mp hx).1) hdo
  have hjg := hj.least _ s.low.pos hdo
  have hjn : 3*j≤n := by
    rw [show n=m*g from mul_comm g m]
    exact Nat.mul_le_mul hv hjg
  exact ⟨D,d,n,j,ht,hr,hd₀,hdj.trans (dvd_mul_right g m),hjn,hj,hm,hD,hs,rfl⟩

theorem rigid_low (s : Split A T h b) (f : Solution A T)
    (hr : RigidChoice (proj h T)) (g : Solution B T) : Low B h := by
  have hg := s.low
  have hv : proj h B*proj h B=proj h T := by rw [←proj_sq,g.labels]
  have hs := hg.cost
  have hn := card_le_card (fill_sub hg.pos B)
  rw [fill_card g.unit hg.pos] at hn
  change B.card≤(proj h B).card*h at hn
  have hc : A.card=B.card := by have := f.width;have := g.width;omega
  have h₁ : (proj h A).card≤(proj h B).card := by
    by_contra! hl
    have hm := Nat.mul_le_mul_right h (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at hm
    omega
  have he := s.outer.width
  have h₂ : (proj h B).card≤(proj h A).card := by
    have h₃ := phase_bound (power_unit g.unit h) (by
      change RigidChoice (proj h B*proj h B);rwa [hv])
    change (proj h B*proj h B).card < 2*(proj h B).card →
      2*(proj h B).card=(proj h B*proj h B).card+1 at h₃
    rw [hv] at h₃
    omega
  exact ⟨hg.pos,hg.many.trans h₁,by rw [←hc];exact (Nat.mul_le_mul_right h h₂).trans_lt hs⟩

end Critical

end Bands
end Directions
