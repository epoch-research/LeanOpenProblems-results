import Submission.FinitePictures25

/-! Exact conversion of a single common role and three dynamic role witnesses
in different drawings to primary-label copies, keeping the genuine marks. -/

open scoped Classical EuclideanGeometry
open Finset EuclideanGeometry
namespace Erdos101.FinitePictures25
open Blocks25

/-- The tagged role-witness interface of `CurveWeb28.MultiCopy`, independent of
the polynomial or its height used to produce the witnesses. -/
structure RoleWitness {W V : Type*} (q : W → Fin 4 → V) (k m c : ℕ) where
  j : Fin 4
  fixed : Fin k ↪ V
  T : Finset (Fin k × (Fin 3 → Fin c))
  g : Fin m → Fin c → V
  realizes : ∀i w,w∈T → ∃e:W, q e j=fixed w.1 ∧ ∀z,q e (j.succAbove z)=g i (w.2 z)
  inj : ∀ i i' u v,Used T u → Used T v → g i u=g i' v → i=i' ∧ u=v
  sep : ∀i p u,Used T u → g i u ≠ fixed p

/-- The red pool consists of the actual used labels from ALL copies. The marks
are an image of (copy,template-edge), so even if several copies present a
common mark we keep genuine mark indices, with no artificial duplicate edges. -/
theorem RoleWitness.copies {W V : Type*} {q : W → Fin 4 → V} {k m c : ℕ}
    (H : RoleWitness q k m c) (hk : 0 < k) : ∃ (B : Finset V) (N : Finset W) (t : W → Fin k),
    Nonempty (Copies m H.T N t (fun e z => q e (H.j.succAbove z))) ∧
    (∀ e∈N,q e H.j=H.fixed (t e)) ∧ (∀ e∈N,∀z,q e (H.j.succAbove z)∈B) ∧
    ∀p∈B,∀i:Fin k,p ≠ H.fixed i := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let pos := {u : Fin c // Used H.T u}
  let x (p : Fin m × pos) := H.g p.1 p.2.val
  have hx : Function.Injective x := by
    intro p q he
    obtain ⟨h1,h2⟩ := H.inj _ _ _ _ p.2.prop q.2.prop he
    exact Prod.ext h1 (Subtype.ext h2)
  let B := univ.image x
  let t (e : W) := Function.invFun H.fixed (q e H.j)
  have dep (i : Fin m) (w : H.T) : ∃e:W,q e H.j=H.fixed w.val.1 ∧
    ∀z,q e (H.j.succAbove z)=H.g i (w.val.2 z) := H.realizes i w w.prop
  choose e ht hg using dep
  let loc (p : Fin m × H.T) := e p.1 p.2
  let N := univ.image loc
  have hin (i : Fin m) (w : H.T) : e i w∈N := mem_image_of_mem loc (mem_univ (i,w))
  have htag (i : Fin m) (w : H.T) : t (e i w)=w.val.1 := by
    dsimp only [t]; rw [ht]; exact Function.leftInverse_invFun H.fixed.injective _
  refine ⟨B,N,t,⟨⟨⟨x,hx⟩,?_⟩⟩,?_,?_,?_⟩
  · intro i w hw
    exact ⟨e i ⟨w,hw⟩,hin _ _,htag _ _,hg _ _⟩
  · intro h hh
    obtain ⟨⟨i,w⟩,-,rfl⟩ := mem_image.mp hh
    dsimp only [loc]; rw [htag,ht]
  · intro h hh z
    obtain ⟨⟨i,w⟩,-,rfl⟩ := mem_image.mp hh
    dsimp only [loc]; rw [hg]
    exact mem_image_of_mem x (mem_univ (i,feature H.T w.prop z))
  · intro p hp u
    obtain ⟨v,-,rfl⟩ := mem_image.mp hp
    exact H.sep v.1 u _ v.2.prop

/-- Obtain a genuine finite sample directly from arbitrary primary 4-roles, in
particular without assuming any global disjointness of the original role pools. -/
theorem RoleWitness.sample {W V : Type*} {q : W → Fin 4 → V} {K n k m c : ℕ}
    (H : RoleWitness q k m c) (hk : 0 < k) (hm : 0 < m) (site : V ↪ ℝ²)
    (cap : NonCollinearFor 5 (Set.range site)) (huniq : ∀e,Function.Injective (q e))
    (hpair : ∀i j : Fin 4,i ≠ j → Function.Injective (fun e => (q e i,q e j)))
    (hline : ∀e,Collinear ℝ (Set.range fun j => site (q e j)))
    (hkN : k ≤ n) (hcN : c ≤ n) (hdense : n^2 ≤ K*H.T.card) : Nonempty (Sample K n m) := by
  classical
  obtain ⟨B,N,t,⟨C⟩,ht,hf,hdis⟩ := H.copies hk
  let f e z := q e (H.j.succAbove z)
  let g (i) := site (H.fixed i)
  have host : RealHost (univ : Finset (Fin k)) B N t f :=
   { tag := g
     site := site
     actual := Set.range site
     cap := cap
     tag_on := (site.injective.comp H.fixed.injective).injOn
     site_on := site.injective.injOn
     tag_in := fun _ _ => mem_univ _
     site_in := hf
     tag_mem := fun _ _ => Set.mem_range_self _
     site_mem := fun _ _ _ => Set.mem_range_self _
     sep := fun _ _ e he j h => hdis _ (hf e he j) _ (site.injective h)
     inj := fun e _ => (huniq e).comp Fin.succAbove_right_injective
     line := fun e he => (hline e).subset (by
       intro p hp
       rcases hp with h|⟨j,rfl⟩
       · exact ⟨H.j,(congrArg site (ht e he)).trans h.symm⟩
       · exact ⟨_,rfl⟩)
     pair := fun j e he e' he' hh => hpair _ _ (Fin.ne_succAbove H.j j) (Prod.ext
       ((ht e he).trans ((congrArg H.fixed (congrArg Prod.fst hh)).trans (ht e' he').symm))
       (congrArg (fun p : Fin k × V => p.2) hh))
     pair' := fun i j hij _ _ _ _ hh => hpair _ _ (Fin.succAbove_right_injective.ne hij) hh }
  exact of_copies hm univ H.T host C (fun _ _ => mem_univ _) Subset.rfl
    (by simpa using hkN) hcN hdense

/-- Quantified obstruction in the exact dimensions of the real polynomial
curve extraction. `c=3*(2400*S^2*k+1)` there. -/
theorem Sparse.no_role (h : Sparse) (L b : ℕ) : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧
    ∀{W V : Type*} (q : W → Fin 4 → V) {c : ℕ}, c ≤ L*k  →  ∀ H : RoleWitness q k m c,
    k*k ≤ b*H.T.card  →  ∀site : V ↪ ℝ², NonCollinearFor 5 (Set.range site)  → 
    (∀e, Function.Injective (q e))  →  (∀i j : Fin 4,i ≠ j → Function.Injective (fun e => (q e i,q e j)))  → 
    (∀e,Collinear ℝ (Set.range fun j => site (q e j)))  →  False := by
  let K := (L+1)^2*(b+1)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨N,hN⟩ := h K hK
  let k := N+1
  have hk : 0 < k := Nat.succ_pos _
  have hkN : N ≤ k := by omega
  refine ⟨k,k,hk,hk,?_⟩
  intro W V q c hc H hmass site hcap hi hp hl
  let n := (L+1)*k
  have hkn : k ≤ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hcn : c ≤ n := hc.trans (Nat.mul_le_mul_right _ (by omega))
  apply (hN n k (hkN.trans hkn) hkN).false
  apply Classical.choice (H.sample hk hk site hcap hi hp hl hkn hcn ?_)
  dsimp only [K,n]
  rw [mul_pow]
  have he := Nat.mul_le_mul_left ((L+1)^2) (hmass.trans (Nat.mul_le_mul_right _ (show b ≤ b+1 by omega)))
  simpa only [pow_two,mul_assoc] using he

end Erdos101.FinitePictures25

#print axioms Erdos101.FinitePictures25.RoleWitness.copies
#print axioms Erdos101.FinitePictures25.RoleWitness.sample
#print axioms Erdos101.FinitePictures25.Sparse.no_role
