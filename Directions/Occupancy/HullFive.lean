module

public import Directions.Occupancy.HullEnergy

/-!
# Five points in general position determine a unique conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {S O T : Finset ℂ} {p x : ℂ}

abbrev Coeff := Fin 6 → ℝ

def eval (x : ℂ) : Coeff →ₗ[ℝ] ℝ where
  toFun q := quadValue (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) x
  map_add' u v := by simp only [Pi.add_apply,quadValue];ring
  map_smul' c u := by simp only [Pi.smul_apply,quadValue,RingHom.id_apply,smul_eq_mul];ring

theorem on_conic : OnConic S ↔ ∃ q : Coeff, q ≠ 0 ∧ ∀ x ∈ S, eval x q = 0 := by
  constructor
  · rintro ⟨a,b,c,d,e,f,hn,ht⟩
    let q : Coeff := ![a,b,c,d,e,f]
    refine ⟨q,?_,fun x hx => ht _ hx⟩
    intro h
    have hz : ∀ i, q i = 0 := fun i => congrFun h i
    exact hn.elim (fun ha => ha (hz 0)) (fun h => h.elim (fun hb => hb (hz 1))
      (fun h => h.elim (fun hc => hc (hz 2)) (fun h => h.elim (fun hd => hd (hz 3))
        (fun h => h.elim (fun he => he (hz 4)) (fun hf => hf (hz 5))))))
  rintro ⟨q,hn,ht⟩
  refine ⟨q 0,q 1,q 2,q 3,q 4,q 5,?_,fun x hx => ht _ hx⟩
  by_contra! h
  apply hn
  funext i
  fin_cases i <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]

theorem two_lines (a b c d : ℂ) :
    ∃ q : Coeff, ∀ x, eval x q = turn a b x * turn c d x := by
  let u := a.im-b.im
  let v := b.re-a.re
  let w := det a b
  let r := c.im-d.im
  let s := d.re-c.re
  let t := det c d
  refine ⟨![u*r,u*s+v*r,v*s,u*t+w*r,v*t+w*s,w*t],?_⟩
  intro x
  change quadValue (u*r) (u*s+v*r) (v*s) (u*t+w*r) (v*t+w*s) (w*t) x = _
  simp only [quadValue,u,v,w,r,s,t,turn,det,sub_re,sub_im]
  ring

theorem basis (hg : General T) (hc : T.card = 5) (x : ↥T) :
    ∃ q : Coeff, ∀ y : ↥T, eval y q = if y = x then 1 else 0 := by
  have hf : (T.erase x.val).card = 4 := by rw [card_erase_of_mem x.property,hc]
  obtain ⟨a,b,c,d,hab,_,_,_,_,hcd,he⟩ := card_eq_four.mp hf
  have hm : ∀ u ∈ ({a,b,c,d} : Finset ℂ), u ≠ x.val ∧ u ∈ T := by
    rw [←he]
    exact fun _ h => mem_erase.mp h
  obtain ⟨ha,ha'⟩ := hm a (by simp)
  obtain ⟨hb,hb'⟩ := hm b (by simp)
  obtain ⟨hc,hc'⟩ := hm c (by simp)
  obtain ⟨hd,hd'⟩ := hm d (by simp)
  obtain ⟨q,hq⟩ := two_lines a b c d
  have hn : eval x q ≠ 0 := by
    rw [hq]
    exact mul_ne_zero (hg.turn_ne ha' hb' x.property hab ha hb)
      (hg.turn_ne hc' hd' x.property hcd hc hd)
  refine ⟨(eval x q)⁻¹ • q,?_⟩
  intro y
  rw [map_smul,smul_eq_mul]
  split
  · next h => rw [h,inv_mul_cancel₀ hn]
  next h =>
    have hy : y.val ∈ T.erase x.val := mem_erase.mpr ⟨fun e => h (Subtype.ext e),y.property⟩
    rw [he] at hy
    simp only [mem_insert,mem_singleton] at hy
    rw [hq y]
    rcases hy with e|e|e|e <;> simp [e,turn,det,mul_comm]

theorem interpolate (hg : General T) (hc : T.card = 5) (f : ↥T → ℝ) :
    ∃ q : Coeff, ∀ y : ↥T, eval y q = f y := by
  choose g hg' using basis hg hc
  refine ⟨∑ x, f x • g x,?_⟩
  intro y
  simp only [map_sum,map_smul,hg',smul_eq_mul,mul_ite,mul_one,mul_zero]
  exact Fintype.sum_ite_eq y f

def test (T : Finset ℂ) (p : ℂ) : Coeff →ₗ[ℝ] ((↥T → ℝ) × ℝ) :=
  (LinearMap.pi (fun x : ↥T => eval x)).prod (eval p)

theorem unique {q : Coeff} (hg : General T) (hc : T.card = 5) (ht : ∀ x ∈ T, eval x q = 0)
    (ho : OnConic (insert p T)) : eval p q = 0 := by
  by_contra hn
  have hi : Function.Injective (test T p) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ Coeff = Module.finrank ℝ ((↥T → ℝ) × ℝ) by
        rw [Module.finrank_pi,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
          Fintype.card_coe,hc,Fintype.card_fin])).mpr
    rintro ⟨f,b⟩
    obtain ⟨u,hu⟩ := interpolate hg hc f
    refine ⟨u + ((b-eval p u)/eval p q) • q, Prod.ext ?_ ?_⟩
    · funext x
      change eval x _ = f x
      rw [map_add,map_smul,ht _ x.property,smul_zero,add_zero,hu]
    change eval p _ = b
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
    ring
  obtain ⟨v,hv,hv'⟩ := on_conic.mp ho
  apply hv
  apply hi
  rw [map_zero]
  refine Prod.ext ?_ (hv' _ (mem_insert_self ..))
  funext x
  exact hv' _ (mem_insert_of_mem x.property)

theorem limit {q : Coeff} (hg : General S) (hS : ∀ x ∈ S, eval x q = 0)
    (ht : T ⊆ S) (ho : OnConic (insert p T)) (hp : eval p q ≠ 0) : T.card ≤ 4 := by
  by_contra! hn
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (show 5 ≤ T.card by omega)
  obtain ⟨u,hu,h⟩ := on_conic.mp ho
  exact hp (unique (hg.mono (hA.trans ht)) hc (fun _ hx => hS _ (ht (hA hx)))
    (on_conic.mpr ⟨u,hu,fun _ hx => h _ (insert_subset_insert p hA hx)⟩))

end Corners

end Directions
