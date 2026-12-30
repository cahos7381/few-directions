module

public import Lift30.Background.Structure.BloomDivide

/-!
# Preserving every parallel pair while ruling out small finite orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

structure Copy (S : Finset ℂ) (f : ℂ → ℂ) : Prop where
  unit : UnitSet S
  inj : Set.InjOn f ↑S
  target : UnitSet (S.image f)
  agree : ∀ a∈S, ∀ b∈S, ∀ c∈S, ∀ d∈S, a*b=c*d ↔ f a*f b=f c*f d

namespace Copy
variable {f : ℂ → ℂ} (u : Copy S f)
include u

theorem prod : (products (S.image f)).card=(products S).card := by
  choose a ha b hb hn hu using (fun z : products S => (mem_products u.unit).mp z.property)
  let g : products S → ℂ := fun z => f (a z)*f (b z)
  have hm : products (S.image f) = (products S).attach.image g := by
    ext z
    rw [mem_products u.target,mem_image]
    constructor
    · rintro ⟨p,hp,q,hq,hne,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      let t : products S := ⟨x*y,(mem_products u.unit).mpr
        ⟨_,hx,_,hy,ne_of_apply_ne f hne,rfl⟩⟩
      exact ⟨t,mem_attach ..,(u.agree _ (ha t) _ (hb t) _ hx _ hy).mp (hu t)⟩
    rintro ⟨t,-,rfl⟩
    exact ⟨_,mem_image_of_mem f (ha t),_,mem_image_of_mem f (hb t),
      fun he => hn t (u.inj (ha t) (hb t) he),rfl⟩
  have hi : Function.Injective g := by
    intro p q he
    apply Subtype.ext
    rw [←hu p,←hu q]
    exact (u.agree _ (ha p) _ (hb p) _ (ha q) _ (hb q)).mpr he
  rw [hm,card_image_of_injective _ hi,card_attach]

theorem numbers : (S.image f).card=S.card ∧ (lines (S.image f)).card=(lines S).card := by
  exact ⟨card_image_of_injOn u.inj,by rw [card_lines,card_lines,←prod_card,←prod_card,u.prod]⟩

end Copy

theorem power_map {f : ℂ → ℂ} (hf : ∀ x y : ℂ, ‖x‖=1 → ‖y‖=1 → f (x*y)=f x*f y)
    (h₁ : f 1=1) (hx : ‖x‖=1) (j : ℕ) : f (x^j)=f x^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,h₁]
  | succ j ih =>
    rw [pow_succ,pow_succ,hf _ _ (by rw [norm_pow,hx,one_pow]) hx,ih]

theorem large_copy (hu : UnitSet S) (hp : 5≤S.card) (h₁ : 1∈S)
    (hk : ¬FitsOrder S k.factorial) :
    ∃ f : ℂ → ℂ, Copy S f ∧ f 1=1 ∧ ∃ N, k<N ∧ ExactOrder (S.image f) N := by
  obtain ⟨z,hz,hz'⟩ := not_subset.mp (mt plain_fit hk)
  have hx := mt (mem_roots (Nat.factorial_pos k)).mpr hz'
  let T := insert (z^k.factorial) (S ∪ S*S)
  have ht : ∀ x∈T, ‖x‖=1 := by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · rw [norm_pow,hu _ hz,one_pow]
    rcases mem_union.mp h with h|h
    · exact hu _ h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    rw [norm_mul,hu _ ha,hu _ hb,one_mul]
  obtain ⟨l,hl,f,hi,hf,hm⟩ := Approximation.model T ht
  have hs : S⊆T := fun _ ha => mem_insert_of_mem (mem_union_left _ ha)
  have hw : S*S⊆T := fun _ ha => mem_insert_of_mem (mem_union_right _ ha)
  have hr : S.image f⊆roots l := image_subset_iff.mpr fun _ ha => (mem_roots hl).mpr (hf _ (hs ha))
  have hv : UnitSet (S.image f) := fun _ ha => roots_unit hl (hr ha)
  have hc : Copy S f := by
    refine ⟨hu,hi.mono (coe_subset.mpr hs),hv,?_⟩
    intro a ha b hb c hc d hd
    rw [←hm _ _ (hu _ ha) (hu _ hb),←hm _ _ (hu _ hc) (hu _ hd)]
    exact ⟨congrArg f,fun he => hi (hw (mul_mem_mul ha hb)) (hw (mul_mem_mul hc hd)) he⟩
  have ht' := hm 1 1 norm_one norm_one
  have hn : f 1≠0 := unit_ne (hv _ (mem_image_of_mem f h₁))
  have ho : f 1=1 := mul_left_cancel₀ hn (by simpa only [mul_one] using ht'.symm)
  obtain ⟨N,hN⟩ := (plain_fit hr).least hl (by rw [hc.numbers.1];exact hp)
  refine ⟨f,hc,ho,N,?_,hN⟩
  by_contra! h
  obtain ⟨F,hF⟩ := hN.fits.more hN.1 (Nat.factorial_pos k) (Nat.dvd_factorial hN.1 h)
  apply hx
  apply hi (mem_insert_self ..) (hs h₁)
  rw [power_map hm ho (hu _ hz),ho]
  exact normalized_power (Nat.factorial_pos k) (by rw [hc.numbers.1];exact hp) hv
    (ho ▸ mem_image_of_mem f h₁) (mem_image_of_mem f hz) hF

end Turn.Moduli

end Directions
