import { randomUUID } from 'node:crypto';
import { existsSync, mkdirSync, writeFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';

const SITE_URL = 'https://iamthakur.com';
const [rawSlug, ...titleParts] = process.argv.slice(2);
const draftId = randomUUID();

if (!rawSlug) {
  console.log('Generated draft ID (paste into your post frontmatter):\n');
  console.log(`draft: true`);
  console.log(`draftId: ${draftId}\n`);
  console.log(`Local preview: http://localhost:4321/blog/drafts/${draftId}`);
  console.log(`Shareable URL: ${SITE_URL}/blog/drafts/${draftId}`);
  console.log('\nOr scaffold a new file directly:');
  console.log('  npm run new-draft -- my-post-slug "Optional Title"');
  process.exit(0);
}

const slug = rawSlug
  .toLowerCase()
  .replace(/[^a-z0-9-]+/g, '-')
  .replace(/(^-|-$)/g, '');

if (!slug) {
  console.error('Error: slug must contain at least one letter or digit.');
  process.exit(1);
}

const title =
  titleParts.join(' ').trim() ||
  slug
    .split('-')
    .map((w) => w.charAt(0).toUpperCase() + w.slice(1))
    .join(' ');

const today = new Date().toISOString().slice(0, 10);
const outPath = resolve(process.cwd(), 'src/content/blog', `${slug}.md`);

if (existsSync(outPath)) {
  console.error(`Error: ${outPath} already exists.`);
  process.exit(1);
}

const content = `---
title: "${title.replace(/"/g, '\\"')}"
subtitle: ""
date: ${today}
tags: []
draft: true
draftId: ${draftId}
---

Write your draft here.
`;

mkdirSync(dirname(outPath), { recursive: true });
writeFileSync(outPath, content, 'utf8');

console.log(`Created ${outPath}\n`);
console.log(`Local preview: http://localhost:4321/blog/drafts/${draftId}`);
console.log(`Shareable URL: ${SITE_URL}/blog/drafts/${draftId}`);
console.log('\nWhen ready to publish, remove `draft` and `draftId` from frontmatter.');
