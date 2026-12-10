import Submission.RichFrame

/-! Complete the frame by rich legs, concatenate with the remainder arms, and orient
these private chains according to each individual original edge of the pattern. -/

namespace E571.RichModel
open Finset SimpleGraph RichFrame RichLinks

variable {F : Pattern} {V : Type} {G : SimpleGraph V}

private theorem from_lists {k : ℕ} (old : (Bool ⊕ F.V) ↪ V)
    (spoke : ∀ v, G.Adj (old (.inl (F.side v))) (old (.inr v))) (q : F.E → List V)
    (hl : ∀ e, (q e).length = k-1) (hd : ∀ e, (q e).Nodup) (hs : ∀ e a, old a ∉ q e)
    (hdis : ∀ e f, e ≠ f → (q e).Disjoint (q f))
    (hc : ∀ e, (old (.inr (F.src e)) :: (q e ++ [old (.inr (F.dst e))])).IsChain G.Adj) :
    HubModel F k G := by
  let mid (z : F.E × Fin (k-1)) := (q z.1).get (Fin.cast (hl z.1).symm z.2)
  have hm (z) : mid z ∈ q z.1 := List.get_mem ..
  have hi : Function.Injective mid := by
    rintro ⟨e,p⟩ ⟨f,r⟩ h
    by_cases he : e = f
    · subst f
      exact Prod.ext rfl (Fin.cast_injective _ ((hd e).get_inj_iff.mp h))
    · exact (List.disjoint_left.mp (hdis e f he) (hm (e,p)) (h ▸ hm (f,r))).elim
  let g : ((Bool ⊕ F.V) ⊕ (F.E × Fin (k-1))) ↪ V :=
    ⟨Sum.elim old mid, Sum.elim_injective.mpr ⟨old.injective,hi,fun a z e ↦ hs z.1 a (e ▸ hm z)⟩⟩
  let f : HubV F k ↪ V := (Equiv.sumAssoc ..).symm.toEmbedding.trans g
  refine ⟨f,spoke,fun e ↦ ?_⟩
  change (old (.inr (F.src e)) :: (List.ofFn (fun i ↦ mid (e,i)) ++ [old (.inr (F.dst e))])).IsChain G.Adj
  have he : List.ofFn (fun i ↦ mid (e,i)) = q e :=
    (List.ofFn_congr (hl e) (q e).get).symm.trans (List.ofFn_get _)
  rw [he]; exact hc e

private theorem orient {k : ℕ} (old : (Bool ⊕ F.V) ↪ V)
    (spoke : ∀ v, G.Adj (old (.inl (F.side v))) (old (.inr v))) (p : F.E → List V)
    (hl : ∀ e, (p e).length = k-1) (hd : ∀ e, (p e).Nodup) (hs : ∀ e a, old a ∉ p e)
    (hdis : ∀ e f, e ≠ f → (p e).Disjoint (p f))
    (hc : ∀ e, (old (.inr (rightV F e)) :: (p e ++ [old (.inr (leftV F e))])).IsChain G.Adj) :
    HubModel F k G := by
  let q (e : F.E) := if F.side (F.src e) then p e else (p e).reverse
  have he (e) (x : V) : x ∈ q e ↔ x ∈ p e := by unfold q; split <;> simp
  apply from_lists old spoke q
  · intro e; unfold q; split <;> simpa using hl e
  · intro e; unfold q; split <;> simpa using hd e
  · exact fun e a h ↦ hs e a ((he e _).mp h)
  · intro e f h
    exact List.disjoint_left.mpr fun _ hx hy ↦ List.disjoint_left.mp (hdis e f h) ((he _ _).mp hx) ((he _ _).mp hy)
  · intro e
    cases h : F.side (F.src e) with
    | true => simpa [rightV,leftV,q,h] using hc e
    | false => simpa [rightV,leftV,q,h] using reverse_chain (hc e)

private def arms {i : ℕ} (f : Slot F i ↪ V) (e : F.E) : List V :=
  List.ofFn fun p : Fin i ↦ f (.inr (.inr (e,p)))

private theorem arm_path {R Y : Finset V} {i n : ℕ} (fr : Frame F G R Y i n) (e : F.E) :
    (fr.f (.inr (.inl (rightV F e))) :: arms fr.f e).IsChain G.Adj ∧
    (fr.f (.inr (.inl (rightV F e))) :: arms fr.f e).getLast? = some (fr.f (armAt F e i le_rfl)) := by
  let u (p : Fin (i+1)) := fr.f (armAt F e p (by have := p.isLt; omega))
  have hs (p : Fin i) : u p.succ = fr.f (.inr (.inr (e,p))) := by simp [u,armAt,tip]
  have he : List.ofFn u = fr.f (.inr (.inl (rightV F e))) :: arms fr.f e := by
    rw [List.ofFn_succ]
    simp only [hs]; rfl
  rw [← he]
  constructor
  · apply List.isChain_ofFn.mpr
    intro t ht
    let p : Fin i := ⟨t,by omega⟩
    change G.Adj (u p.castSucc) (u p.succ)
    rw [hs]; exact fr.armStep e p
  · rw [List.ofFn_succ_last, List.getLast?_concat]; rfl

/-- Sufficient collision budget: the whole marked frame, all earlier rich-chain
interiors, and space to choose and concatenate one more alternating chain. -/
def capacity (F : Pattern) (i n j : ℕ) :=
  Fintype.card (Slot F i) + Fintype.card F.E * (n*j-1) + n*(j+2)

theorem complete [Fintype V] {R Y : Finset V} {i n k j C M : ℕ} (fr : Frame F G R Y i n)
    (hj : 0 < j) (hn : 0 < n) (hk : i+n*j = k) (hC : capacity F i n j ≤ C)
    (hm : C ≤ M) (hR : C < R.card) (hY : C < Y.card) (hr : ∀ x ∈ R, ∀ y ∈ Y, Rich G j M x y) :
    HubModel F k G := by
  classical
  let Z := univ.image fr.f
  have hZ : Z.card ≤ Fintype.card (Slot F i) := card_image_le
  have hmem (a : Slot F i) : fr.f a ∈ Z := mem_image_of_mem _ (mem_univ a)
  obtain ⟨p,hp,hd⟩ := family (G := G) (fun e ↦ fr.f (armAt F e i le_rfl))
    (fun e ↦ fr.f (.inr (.inl (leftV F e)))) (n*j) Z fun e U hU ↦
      long_leg hj hr hm hR hY (fr.inY e) hn (fr.inBin e) U (by unfold capacity at hC; omega)
  let old : (Bool ⊕ F.V) ↪ V := ((Function.Embedding.refl Bool).sumMap Function.Embedding.inl).trans fr.f
  let a (z : F.E × Fin i) := fr.f (.inr (.inr z))
  have ai : Function.Injective a := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (fr.f.injective h))
  have ase (z) (u : Bool ⊕ F.V) : a z ≠ old u := by
    cases u <;> intro h <;> cases fr.f.injective h
  have amem {e x} (h : x ∈ arms fr.f e) : ∃ q : Fin i, a (e,q) = x := List.mem_ofFn.mp h
  have az {e x} (h : x ∈ arms fr.f e) : x ∈ Z := by
    obtain ⟨q,rfl⟩ := amem h; exact hmem _
  have oz (u : Bool ⊕ F.V) : old u ∈ Z := hmem _
  let full (e : F.E) := arms fr.f e ++ p e
  apply orient old fr.spoke full
  · intro e
    have hl := (hp e).len
    simp only [full,arms,List.length_append,List.length_ofFn]; omega
  · intro e
    apply List.nodup_append.mpr
    refine ⟨List.nodup_ofFn.mpr (fun x y h ↦ congrArg Prod.snd (ai (a₁ := (e,x)) (a₂ := (e,y)) h)),
      (hp e).nd, ?_⟩
    rintro x hx y hy rfl
    exact (hp e).avoid _ hy (az hx)
  · intro e u h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨q,he⟩ := amem h; exact ase _ _ he
    · exact (hp e).avoid _ h (oz u)
  · intro e f hef
    apply List.disjoint_left.mpr
    intro x hx hy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨q,hq⟩ := amem hx; obtain ⟨r,hr⟩ := amem hy
      exact hef (congrArg Prod.fst (ai (hq.trans hr.symm)))
    · exact (hp f).avoid _ hy (az hx)
    · exact (hp e).avoid _ hx (az hy)
    · exact List.disjoint_left.mp (hd e f hef) hx hy
  · intro e
    obtain ⟨har,hend⟩ := arm_path fr e
    obtain ⟨hfirst,hrest⟩ := List.isChain_cons.mp (hp e).chain
    have joined := har.append hrest (fun x hx y hy ↦ by
      rw [hend] at hx; obtain rfl := Option.some.inj hx; exact hfirst y hy)
    change (fr.f (.inr (.inl (rightV F e))) :: ((arms fr.f e ++ p e) ++
      [fr.f (.inr (.inl (leftV F e)))])).IsChain G.Adj
    simpa only [List.cons_append,List.append_assoc] using joined

end E571.RichModel
