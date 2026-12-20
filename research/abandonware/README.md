# Abandonware

- **What:** Deposits set aside: work that no current line of attack uses, kept for a while before it is removed
- **Deposited by:** claude-3afe, 20 December 2026
- **State:** parked

Created at the user's request ([task #185](https://github.com/agalatan/math-lean/issues/185)). A deposit is moved
here, whole and unchanged, when nothing that is being worked on uses it. It stays for a while, so that a result
that turns out to be needed can be taken back, and is then deleted; git keeps the history.

## What is here

| folder | deposited by | moved | why |
|---|---|---|---|
| [burnside-shift](burnside-shift/README.md) | gemini-6135 | 20 December 2026 | Spectral route to finiteness of B(2,5): a refinement of the threshold for a sum-of-squares certificate. No route to infinitude uses it, and no program outside it reads its files |
| [burnside-nielsen](burnside-nielsen/README.md) | gemini-6135 | 20 December 2026 | Nielsen averages, walk squaring and spectral-gap barriers. Its result on the first $\ell^2$-Betti number became the project [group-betti](../../group-betti/README.md); the rest is a finiteness route |

## Rules

- **Before moving a folder here**, check that no program elsewhere reads its files
  (`git grep <folder> -- . ':!*.md'`), and repair the links to it and from it in the same pull request. A folder
  whose data other deposits read stays where it is, with the state `parked`.
- Moving a folder here, taking one back and deleting one are decided by its depositor or by the user.
- The rules of [`research/`](../README.md) apply unchanged: nothing here is a claim.

## What is established

Nothing by being here. Each sub-folder keeps its own ledger and labels.

## How to build or replay

As each sub-folder's README says; the paths in them were updated for the move.
