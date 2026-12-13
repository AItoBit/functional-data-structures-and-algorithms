# 10 · Elementary Data Structures

Lean 4 formalization of Chapter 10 of *Introduction to Algorithms*, third edition, by Cormen, Leiserson, Rivest, and Stein. Import `Elementary` for the chapter.

```sh
lake build
lake env lean Audit.lean
lake env lean --run Examples.lean
```

The audit traverses the dependencies of all logical declarations in the chapter modules and checks them against Lean's standard foundations. The examples exercise the executable algorithms.

| Material | Lean development |
| --- | --- |
| §10.1 and 10.1-1 to 10.1-5 | `Stack`, `Queue`, and `Deque` cover LIFO and FIFO contents, shared-array stacks, bounded circular buffers, underflow, overflow, and the chapter's operation traces. The textbook queue reserves one slot. The deque stores its size and can use all slots. |
| 10.1-6 and 10.1-7 | `Adapters` gives a two-stack queue with a potential proof for every operation sequence and a two-queue stack with one FIFO insertion per push and exactly 2n−1 abstract FIFO operations per nonempty pop. |
| §10.2 and 10.2-1 to 10.2-8 | The `Linked` modules model node addresses and pointer writes, singly and doubly linked operations, sentinel search, circular splicing, in-place reversal, and XOR links. |
| §10.3 and 10.3-1 to 10.3-5 | `Objects` relates packed and parallel arrays and proves the free-list allocation and release contracts. `CompactSwap` and `Compact` verify bounded local rewiring and compaction into a live prefix and a free suffix while preserving both traversals. `CompactPool` maintains the live prefix across allocation and release. |
| §10.4 and 10.4-1 to 10.4-6 | `BinaryTrees` checks the concrete index example and verifies recursive, explicit-stack, and read-only parent-cursor traversals. `RootedTrees` verifies left-child/right-sibling traversal and the two-pointer representation. The read-only walk takes a node-count upper bound as its loop budget. Compressed parent lookup walks the rightward sibling suffix. |
| 10-1 List operation costs | `ListCosts` records the cost classification for all 28 cases and verifies the metered algorithms and local-link lemmas described below. |
| 10-2 Mergeable list heaps | `ListHeap`, `ListHeapSort`, and `ListSplice` verify sorted merge, unsorted union with duplicate removal, and constant-pointer-write splice for disjoint lists with stored endpoints. |
| 10-3 Randomized compact-list search | The `Search` modules verify coupling through the same draws, the rank-distance tail probabilities, the expected iteration bound of 4⌊√n⌋ for any query on a compact distinct-key layout, and exact linear work on an all-equal counterexample. |

## Cost models

Array and pointer maps model random-access memory. The work bounds count the reads, writes, tests, visits, or abstract operations specified in each module. Lean's functional map representation has its own execution costs. Traversals that emit output can take a sink as an argument so the accumulated output does not count toward their auxiliary storage.

Problem 10-1 assumes that singly linked lists store the head, doubly linked lists have access to both endpoints, and deletion and order-neighbor queries receive the address of the node. It uses distinct keys. The classification is as follows.

| Operation | Unsorted singly | Sorted singly | Unsorted doubly | Sorted doubly |
| --- | --- | --- | --- | --- |
| Search | Θ(n) | Θ(n) | Θ(n) | Θ(n) |
| Insert | Θ(1) | Θ(n) | Θ(1) | Θ(n) |
| Delete | Θ(n) | Θ(n) | Θ(1) | Θ(1) |
| Successor | Θ(n) | Θ(1) | Θ(n) | Θ(1) |
| Predecessor | Θ(n) | Θ(n) | Θ(n) | Θ(1) |
| Minimum | Θ(n) | Θ(1) | Θ(n) | Θ(1) |
| Maximum | Θ(n) | Θ(n) | Θ(n) | Θ(1) |

The general unsorted heap union is verified with an upper work bound for the implemented split-and-merge algorithm.

A supplied node permits bounded local relinking in the doubly linked case. Sorted order gives the successor directly, and a back link gives the predecessor. Sorted insertion or search can require reaching the middle of the list. An unsorted extremum or order neighbor can be hidden at an unvisited node. A singly linked list without a tail pointer requires a traversal to reach the final node or to find the predecessor of a node near the end. The Lean table records the classification and proves bounds for specified algorithms and scans. The universal lower-bound arguments here are informal.
