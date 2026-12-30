/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.TwelvePacket

/-!
# Partitioning the normalized column
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Fourteen
open _root_.Fourteen.Torsion

theorem card_roots {h : ℕ} (hh : 0 < h) : (roots h).card = h :=
  (Complex.isPrimitiveRoot_exp h hh.ne').card_nthRootsFinset
open scoped ComplexConjugate
namespace Panel
open Six

variable {M N : Multiset ℂ} {m : ℕ} {x y z e f ω : ℂ} {U : Finset ℂ}

theorem split_kind (hm : Odd m) (hw : IsPrimitiveRoot ω 3)
    (hu : ∀ x∈M,x^m=1) (hc : M.card=6) (hs : M.sum+conj M.sum=0)
    (hx : x∈M) (hn : x^3≠1) (h : ∃ A B, ∀ y, traceProd M y=(triple y)^2-A*triple y+B) :
    ω^m=1 ∧ ∃ R S, M=R+S ∧ Kind m ω R ∧ Kind m ω S := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨y,z,N,rfl,he⟩ := choose_orbit hm hw (hu _ hx) hn hx h
  have hc' : N.card=3 := by simp only [Multiset.card_cons] at hc;omega
  obtain ⟨a,b,c,rfl⟩ := Multiset.card_eq_three.mp hc'
  have he' : echo a+echo b+echo c=0 := by
    simp only [Multiset.sum_cons,Multiset.insert_eq_cons,Multiset.sum_singleton,map_add] at hs
    unfold echo at he ⊢
    linear_combination hs-he
  obtain ⟨hl,hR⟩ := classify_kind hm hw (hu _ hx) (hu y (by simp)) (hu z (by simp)) he
  have hS := (classify_kind hm hw (hu a (by simp)) (hu b (by simp)) (hu c (by simp)) he').2
  exact ⟨hl,_,_,by simp only [Multiset.cons_add,zero_add]; rfl,hR,hS⟩

def bundle (U : Finset ℂ) (e f : ℂ) : Multiset ℂ := U.val+(e ::ₘ f ::ₘ 0)

structure Sextet (m : ℕ) (U : Finset ℂ) (e f : ℂ) : Prop where
  odd : Odd m
  card : U.card=4
  roots : ∀ x∈U,x^m=1
  left : e^m=1
  right : f^m=1
  distinct : e≠f
  prod : (∏ x∈U,x)=e*f
  inverse : (bundle U e f).sum+conj (bundle U e f).sum=0

theorem bundle_mem : x∈bundle U e f ↔ x∈U ∨ x=e ∨ x=f := by simp [bundle,or_left_comm]

theorem bundle_sum : (bundle U e f).sum=(∑ i∈U,i)+e+f := by simp [bundle,sum_val,add_left_comm,add_assoc]

namespace Sextet

variable (d : Sextet m U e f)

include d
theorem all_roots (x) (h : x∈bundle U e f) : x^m=1 := by
  rcases bundle_mem.mp h with h|rfl|rfl
  · exact d.roots x h
  · exact d.left
  exact d.right

theorem all_product : (bundle U e f).prod=(e*f)^2 := by
  simp only [bundle,Multiset.prod_add,prod_val,id_eq,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,d.prod,sq]

theorem witness : ∃ x∈U,x^3≠1 := by
  by_contra! h
  have hs : U⊆_root_.Fourteen.roots 3 := fun i hi => (mem_roots (by decide)).mpr (h i hi)
  have ht := card_le_card hs
  rw [d.card,card_roots (by decide)] at ht
  omega

theorem cubic :
    ∃ A B, ∀ y, traceProd (bundle U e f) y=(triple y)^2-A*triple y+B := by
  have hv : ∀ x∈bundle U e f,‖x‖=1 :=
    fun _ h => root_unit (positive d.odd) (d.all_roots _ h)
  have hs := d.inverse
  have hp := d.all_product
  obtain ⟨a,b,c,g,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := card_eq_four.mp d.card
  have hM : bundle {a,b,c,g} e f=a ::ₘ b ::ₘ c ::ₘ g ::ₘ e ::ₘ f ::ₘ 0 := by
    unfold bundle
    rw [insert_val_of_notMem (by simp [h₁,h₂,h₃]),insert_val_of_notMem (by simp [h₄,h₅]),
      insert_val_of_notMem (by simp [h₆])]
    rfl
  rw [hM] at hs
  have hsum : (a+b+c+g+e+f)+conj (a+b+c+g+e+f)=0 := by
    simpa [add_assoc] using hs
  refine (trace_four_two d.odd (d.roots a (by simp)) (d.roots b (by simp))
    (d.roots c (by simp)) (d.roots g (by simp)) d.left d.right hsum hM).resolve_right ?_
  intro hh
  exact five_contradiction hv hh (bundle_mem.mpr (Or.inr (Or.inl rfl)))
    (bundle_mem.mpr (Or.inr (Or.inr rfl))) d.distinct hp

theorem split (hw : IsPrimitiveRoot ω 3) :
    ω^m=1 ∧ ∃ R S, bundle U e f=R+S ∧ Kind m ω R ∧ Kind m ω S := by
  obtain ⟨a,ha,h₃⟩ := d.witness
  exact split_kind d.odd hw d.all_roots (by simp [bundle,d.card]) d.inverse
    (bundle_mem.mpr (Or.inl ha)) h₃ d.cubic

end Sextet
end Panel
end Fourteen
