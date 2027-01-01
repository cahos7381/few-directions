/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Heights.FreeHeightConfig

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

open Label

namespace Heights

namespace Config

variable {d n r : ℕ} {q : Fin d → ℂ} (P : Config q n r)

/-! A lacunary scalar on the i-th site makes the projected horizontal
coordinates distinct. Two anchor sites alone have first coordinate zero. -/

def weight (i : Fin n) : ℚ := 3^i.val

theorem weight_pos (i : Fin n) : 0<weight i := by unfold weight;positivity

theorem weight_inj : Function.Injective (weight (n:=n)) := by
  intro i j he
  exact Fin.ext ((pow_right_strictMono₀ (by norm_num : (1:ℚ)<3)).injective he)

def first : Point := (0,1)

def second : Point := (0,(q P.base)⁻¹)

def site (i : Fin n) : Point := (weight i*P.v (P.pick i),ordinate q (P.level i))

def template := insert first (insert P.second (univ.image P.site))

theorem collapse : ∃ f : ℂ →+ ℂ,
    (∀ {a : ℂ}, a∈field q → ∀ x, f (a*x)=a*f x) ∧
    (∀ j, f (P.v j)=1) := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend P.linear.repr
  let f : ℂ →+ ℂ := {
    toFun := fun x => ∑ j, (g x j:ℂ)
    map_zero' := by simp
    map_add' := by intros;simp [sum_add_distrib]
  }
  refine ⟨f,?_,?_⟩
  · intro a ha x
    let z : field q := ⟨a,ha⟩
    have h : g (a*x)=z • g x := g.map_smul z x
    change (∑ j, (g (a*x) j:ℂ))=a*∑ j, (g x j:ℂ)
    rw [h,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_apply,smul_eq_mul,IntermediateField.coe_mul]
  intro j
  let y : Submodule.span (field q) (Set.range P.v) :=
    ⟨P.v j,Submodule.subset_span (Set.mem_range_self j)⟩
  have h : g (P.v j)=Finsupp.single j 1 :=
    (LinearMap.congr_fun hg y).trans (P.linear.repr_eq_single j y rfl)
  change (∑ i, (g (P.v j) i:ℂ))=1
  simp [h,Finsupp.single_apply,apply_ite]

theorem projection : ∃ f : ℂ →+ ℂ,
    (∀ {a : ℂ}, a∈field q → ∀ x, f (a*x)=a*f x) ∧
    (∀ i, f (P.site i).1=(weight i:ℂ)) := by
  obtain ⟨f,hm,h⟩ := P.collapse
  refine ⟨f,hm,?_⟩
  intro i
  have hw : (weight i:ℂ)∈field q := SubfieldClass.ratCast_mem _ _
  rw [site]
  dsimp only
  rw [hm hw,h,mul_one]

theorem site_nonzero (i : Fin n) : (P.site i).1≠0 := by
  have hw := weight_pos i
  exact mul_ne_zero (by exact_mod_cast hw.ne') (P.linear.ne_zero _)

theorem site_inj : Function.Injective P.site := by
  obtain ⟨f,_,hf⟩ := P.projection
  intro i j he
  apply weight_inj
  have hh := (hf i).symm.trans ((congrArg (fun p : Point => f p.1) he).trans (hf j))
  exact_mod_cast hh

theorem second_ne : P.second≠first :=
  fun h => P.positive.one_ne _ (inv_eq_one.mp (congrArg Prod.snd h))

theorem no_first : first∉univ.image P.site := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact P.site_nonzero i (congrArg Prod.fst he)

theorem no_second : P.second∉univ.image P.site := by
  intro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact P.site_nonzero i (congrArg Prod.fst he)

theorem first_out : first∉insert P.second (univ.image P.site) := by
  simp [P.second_ne.symm,P.no_first]

theorem card : P.template.card=n+2 := by
  rw [template,card_insert_of_notMem P.first_out,card_insert_of_notMem P.no_second,
    card_image_of_injective _ P.site_inj,card_univ,Fintype.card_fin]

end Config

end Heights

end Directions.Critical.ComplexGap.Levels.Free
