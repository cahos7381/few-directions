module

public import Addenda.Counting.Corona28RunnerTriple

/-!
# The converse count for finite or infinite three-layer steps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


variable {e : ℕ} {v : ℂ}

theorem pair_root (hv : ‖v‖=1) (hd : Distinct v 4) :
    Solution (arc v 2) (arc v 3) ∧ Alone (arc v 2) 1 ∧ Reduced (arc v 2) := by
  have hn := unit_ne hv
  have hc := hd.card (n:=2) hn (by decide)
  have h₁ : v≠1 := by simpa using hd 1 (by decide) (by decide)
  have h₂ : v*v≠1 := by rw [←pow_two];exact hd 2 (by decide) (by decide)
  refine ⟨⟨arc_norm hv _,arc_products (by decide : 0<2),by rw [hc,hd.card hn (by decide)]⟩,
    ⟨mem_arc.mpr ⟨0,by decide,pow_zero _⟩,?_⟩,?_⟩
  · intro x hx y hy he
    rw [pair_arc,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl
    · rfl
    rcases hy with rfl|rfl
    · exact (h₁ (by simpa using he)).elim
    exact (h₂ (by simpa using he)).elim
  intro j f
  have h := Nat.mul_le_mul_right j f.many
  have hp := f.pos
  have hm := f.cost
  omega

theorem triple_projection (he : 0<e) (hv : ‖v‖=1) :
    proj (2*e) (triple e v)=arc v 3 := by
  have hh : 0<2*e := by omega
  exact assemble_proj hh (arc_norm hv _) (mem_arc.mpr ⟨0,by decide,pow_zero _⟩)
    ⟨_,target_inside he⟩ (fun _ hx => (mem_roots hh).mp (mem_erase.mp hx).2)

theorem triple_slice (he : 0<e) (v : ℂ) :
    slice (2*e) (triple e v) 1=hole e (Phase.target e) := by
  have hh : 0<2*e := by omega
  exact assemble_slice hh (fun _ hx => (mem_roots hh).mp (mem_erase.mp hx).2)

theorem triple_rigid (he : 0<e) (hv : ‖v‖=1) (hd : Distinct v 4) :
    RigidChoice (triple e v) := by
  intro z hz
  have ht := triple_projection he hv
  have hr : RigidChoice (proj (2*e) (triple e v)) := by
    rw [ht]
    exact arc_aperiodic (by decide) (unit_ne hv) hd
  have hpow : z^(2*e)=1 := by
    apply hr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := in_proj.mp hx
    exact in_proj.mpr ⟨_,hz _ hy,mul_pow ..⟩
  have hs : RigidChoice (slice (2*e) (triple e v) 1) := by
    rw [triple_slice he]
    exact hole_rigid he (double_root he (Phase.target_pow he))
  apply hs
  intro x hx
  obtain ⟨hx,hx'⟩ := in_slice.mp hx
  exact in_slice.mpr ⟨hz _ hx,by rw [mul_pow,hpow,hx',one_mul]⟩

theorem triple_not_punctured (he : 0<e) (hv : ‖v‖=1) (hd : Distinct v 4) :
    ¬Punctured (triple e v) (3*e) := by
  intro h
  have ho := puncture_step h (by omega)
  have ht := triple_projection he hv
  have hv' : v∈proj (2*e) (triple e v) := by
    rw [ht];exact mem_arc.mpr ⟨1,by decide,pow_one _⟩
  have h₁ : 1∈triple e v := mem_union_right _ (target_inside he)
  obtain ⟨x,hx,he⟩ := in_proj.mp hv'
  have hc := ho _ hx _ h₁
  rw [one_pow,show 2*(3*e)=2*e*3 by ring,pow_mul,he] at hc
  exact hd 3 (by decide) (by decide) hc

theorem triple_solution (he : 0<e) (hv : ‖v‖=1) (hd : Distinct v 4) :
    ∃ A:Finset ℂ, Solution A (triple e v) ∧ Split A (triple e v) (2*e) 1 ∧
      proj (2*e) A=arc v 2 := by
  have hh : 0<2*e := by omega
  obtain ⟨E,s⟩ := hole_has_solution he (Phase.target_pow he)
  obtain ⟨g,hg,-⟩ := pair_root hv hd
  have hc : ∀ x∈E, x^(2*e)=1 := fun _ hx => (mem_roots hh).mp
    (((solution_hole he (Phase.target_pow he)).mp s).1.sub hx)
  have he' : E.card=e := by
    have := hole_size he (double_root he (Phase.target_pow he))
    have := s.width
    omega
  have hn : E.Nonempty := card_pos.mp (by omega)
  let A := Critical.assemble (2*e) (arc v 2) 1 E
  have hp : proj (2*e) A=arc v 2 := assemble_proj hh g.unit hg.1 hn hc
  have hs : slice (2*e) A 1=E := assemble_slice hh hc
  have hm : (arc v 2).card=2 := hd.card (unit_ne hv) (by decide)
  have ha : A.card=((arc v 2).card-1)*(2*e)+E.card := assemble_card hh g.unit hg.1 hc
  have hf := assemble_solution hh g hg s hc
  rw [one_mul] at hf
  refine ⟨A,hf,⟨⟨hh,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,hp⟩
  · rw [hp,hm]
  · rw [hp,ha,hm];omega
  · rw [hs,he']
  · rwa [hp]
  · rw [hp,triple_projection he hv];exact g
  · rw [one_mul,hs,triple_slice he];exact s
  · rw [one_mul,triple_slice he];exact hole_rigid he (double_root he (Phase.target_pow he))
  · rw [hp,hs,ha]
  rw [hp,hs];rfl

theorem triple_count (he : 0<e) (hv : ‖v‖=1) (hd : Distinct v 4) :
    (catalogue (triple e v)).card=(primitiveWords e).card := by
  have hr := triple_rigid he hv hd
  obtain ⟨A,f,s,hs⟩ := triple_solution he hv hd
  have hg : RigidChoice (proj (2*e) (triple e v)) := by
    rw [triple_projection he hv]
    exact arc_aperiodic (by decide) (unit_ne hv) hd
  have hf : proj (2*e) (triple e v)≠layer (proj (2*e) (triple e v)).card ((1:ℂ)^2) := by
    rw [triple_projection he hv,hd.card (unit_ne hv) (by decide)]
    intro h
    have hi : v∈arc v 3 := mem_arc.mpr ⟨1,by decide,pow_one _⟩
    have hy := (mem_layer (by decide : 0<3) (by norm_num : (1:ℂ)^2≠0)).mp (h.subset hi)
    exact hd 3 (by decide) (by decide) (by simpa using hy)
  have he' : Reduced (proj (2*e) A) := by rw [hs];exact (pair_root hv hd).2.2
  rw [catalogue_nonfull s f hr (by omega) (fun _ => rigid_low s f hg) he' hf,one_mul,
    triple_slice he,decoded_count he (Phase.target_pow he)]

theorem TripleForm.value (w : TripleForm T e) (he : 0<e) :
    (catalogue T).card=(primitiveWords e).card := by
  obtain ⟨a,v,ha,hv,hd,rfl⟩ := w
  obtain ⟨A,f,-⟩ := triple_solution he hv hd
  have ht : UnitSet (triple e v) := by rw [←f.labels];exact f.unit.prod f.unit
  rw [catalogue_rotation ht f.odd ha,triple_count he hv hd]

theorem triple_exact (he : 0<e) (hv : ‖v‖=1) (hd : Distinct v 4) :
    UnitSet (triple e v) ∧ RigidChoice (triple e v) ∧ ¬Punctured (triple e v) (3*e) ∧
      (triple e v).card+1=2*(3*e) ∧ (catalogue (triple e v)).card=(primitiveWords e).card := by
  obtain ⟨A,f,s,hp⟩ := triple_solution he hv hd
  refine ⟨by rw [←f.labels];exact f.unit.prod f.unit,triple_rigid he hv hd,
    triple_not_punctured he hv hd,?_,triple_count he hv hd⟩
  have hw := s.inner.width
  rw [one_mul,triple_slice he] at hw
  have hm := hole_size he (double_root he (Phase.target_pow he))
  rw [←f.width,s.size,hp,hd.card (unit_ne hv) (by decide)]
  omega

theorem TripleForm.valid (w : TripleForm T e) (he : 0<e) :
    UnitSet T ∧ RigidChoice T ∧ ¬Punctured T (3*e) ∧ T.card+1=2*(3*e) := by
  obtain ⟨a,v,ha,hv,hd,rfl⟩ := w
  obtain ⟨hu,hr,hp,hw,-⟩ := triple_exact he hv hd
  have hn := unit_ne ha
  refine ⟨unit_shift ha hu,rigid_shift hn hr,?_,by rwa [shift_size hn]⟩
  rintro ⟨x,hx,he'⟩
  apply hp
  refine ⟨a⁻¹*x,by rw [norm_mul,norm_inv,ha,hx,inv_one,one_mul],?_⟩
  rw [←shift_comp,←he',shift_comp,inv_mul_cancel₀ hn,shift_one]

end Directions.Corona
