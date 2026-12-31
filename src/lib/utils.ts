import { getCollection, type CollectionEntry } from 'astro:content';

export const formatDate = (d: Date) =>
  d.toLocaleDateString('en-US', { year: 'numeric', month: 'short', day: 'numeric', timeZone: 'UTC' });

export const tagSlug = (tag: string) =>
  tag.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/(^-|-$)/g, '');

export const readingTime = (body = '') => {
  const words = body.replace(/```[\s\S]*?```/g, '').split(/\s+/).filter(Boolean).length;
  return Math.max(1, Math.round(words / 230));
};

/** The post's `thumbnail`, or else the first image in its body. */
export const postImage = (post: CollectionEntry<'blog'>) =>
  post.data.thumbnail ?? post.body?.match(/!\[[^\]]*\]\(([^)\s]+)/)?.[1];

const byNewest = (a: CollectionEntry<'blog'>, b: CollectionEntry<'blog'>) =>
  b.data.date.valueOf() - a.data.date.valueOf();

/** Published posts, newest first. Never includes drafts. */
export async function getPosts() {
  const posts = await getCollection('blog', ({ data }) => !data.draft);
  return posts.sort(byNewest);
}

/** Unlisted drafts with a `draftId`, built at `/blog/drafts/<draftId>` in dev and prod. */
export async function getShareableDrafts() {
  const drafts = await getCollection('blog', ({ data }) => data.draft && Boolean(data.draftId));
  const seen = new Set<string>();
  for (const draft of drafts) {
    const id = draft.data.draftId!;
    if (seen.has(id)) {
      throw new Error(`Duplicate draftId "${id}" found in blog post "${draft.id}".`);
    }
    seen.add(id);
  }
  return drafts.sort(byNewest);
}

/** Local-only drafts (`draft: true` without `draftId`), rendered in `npm run dev` only. */
export async function getLocalDrafts() {
  if (!import.meta.env.DEV) return [];
  const drafts = await getCollection('blog', ({ data }) => data.draft && !data.draftId);
  return drafts.sort(byNewest);
}

/** All drafts (shareable + local-only), for the dev-only preview list on `/blog`. */
export async function getDevDrafts() {
  if (!import.meta.env.DEV) return [];
  const drafts = await getCollection('blog', ({ data }) => data.draft);
  return drafts.sort(byNewest);
}
