const { chromium } = require('playwright');
(async () => {
  const b = await chromium.launch();
  const p = await b.newPage({ viewport: { width: 1280, height: 900 }, deviceScaleFactor: +process.argv[4]||1 });
  await p.goto('http://127.0.0.1:8080/index.php?title=' + encodeURIComponent(process.argv[2]), { waitUntil: 'networkidle' });
  await p.screenshot({ path: process.argv[3], fullPage: true });
  await b.close();
})();
